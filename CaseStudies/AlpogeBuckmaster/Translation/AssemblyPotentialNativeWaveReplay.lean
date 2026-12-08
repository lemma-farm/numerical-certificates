import Translation.AssemblyPotentialNativeWaveProgram
import Translation.AssemblyPotentialNativeWaves

namespace AlpogeBuckmaster.Translation.AssemblyPotential.WaveProgram

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Assembly CellCalculus
open AssemblyRows (WeakMargins StrictMargins crossPad crossPad_eval)
open AssemblyRows.NativeBand (tableCoeff)
open AssemblyGamma (Poly reference physical)
open private ref from Translation.AssemblyGammaPolynomials
open TreeCandidate.Program (read read_pairKernel)
open CellReductionCredit
open CellReductionPivot (binary power finiteSum Arithmetic)
open private normSum normSum_at normSqSum normSqSum_at minus trace equalIndicator
  from Translation.AssemblyPotentialNativeWaveProgram
open private collect from Translation.AssemblyRowCrossCoefficients
open private strainEntryBound gradEntryBound from Translation.AssemblyPotentialNativeWaves
open private memberMargin from Translation.AssemblyRowFunctionalBudgets
noncomputable section

private theorem sqrtRat_at (a b : ℤ) (w : Tensor P) :
    scalarAt (sqrtRatMap a b) w = Real.sqrt ((a : ℝ) / (b : ℝ)) := rfl

private theorem weak_le (rs : List (Region P [R0])) (w : (CellReductionCredit.scalarCertificate rs).witness)
    (a b : ScalarMap P) (h : weak a b ∈ rs) :
    scalarAt a w.val ≤ scalarAt b w.val :=
  (CreditEval.weakOrder_iff _ _).mp (weak_of_witness rs w a b h)

private theorem normSqSum_zero (a : Column P d) (w : Tensor P)
    (h : scalarAt (normSqSum a) w ≤ 0) :
    tableCoeff (read a w) = 0 := by
  rw [normSqSum_at] at h
  have zero : (∑ i, ∑ j, ‖tableCoeff (read a w) i j‖ ^ 2) = 0 :=
    le_antisymm h (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  funext i j
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp zero i (Finset.mem_univ _)
  have val := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp row j (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp val)

private theorem normSum_bound (a : Column P d) (w : Tensor P) (f : CellPoly)
    (hf : f.deg ≤ d) (readAt : tableCoeff (read a w) = crossPad f hf) :
    cellPolyBound f ≤ scalarAt (normSum a) w := by
  classical
  rw [normSum_at, readAt]
  unfold cellPolyBound
  rw [← Fintype.sum_prod_type (fun ij : Fin (f.deg+1) × Fin (f.deg+1) => ‖f.coef ij.1 ij.2‖),
    ← Fintype.sum_prod_type (fun ij : Fin (d+1) × Fin (d+1) => ‖crossPad f hf ij.1 ij.2‖)]
  let e : Fin (f.deg+1) × Fin (f.deg+1) → Fin (d+1) × Fin (d+1) :=
    fun ij => (ij.1.castLE (by omega), ij.2.castLE (by omega))
  have he : Function.Injective e := by
    intro i j h
    exact Prod.ext (Fin.ext (congrArg (fun v => v.1.val) h)) (Fin.ext (congrArg (fun v => v.2.val) h))
  refine Finset.sum_le_sum_of_injOn e (fun i _ j _ h => he h) (Finset.subset_univ _) ?_
    (fun _ _ _ => norm_nonneg _)
  intro i _
  have eq : crossPad f hf (e i).1 (e i).2 = f.coef i.1 i.2 := by
    unfold crossPad collect
    change (∑ u, if e i = e u then f.coef u.1 u.2 else 0) = _
    simp [he.eq_iff, Finset.sum_ite_eq']
  rw [eq]

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {Q : CouplingEntries D R}

structure Operands.Matches (s : Operands P D.mesh.count) (w : Tensor P) (Q : CouplingEntries D R) : Prop where
  strain : ∀ K ι i j, ∃ h : (D.model.strain.comp K ι i j).deg ≤ s.degree K,
    tableCoeff (read (s.strain K ι i j) w) = crossPad (D.model.strain.comp K ι i j) h
  grad : ∀ K ι i j, ∃ h : (D.model.vorticityGrad.comp K ι i j).deg ≤ s.degree K,
    tableCoeff (read (s.grad K ι i j) w) = crossPad (D.model.vorticityGrad.comp K ι i j) h
  labels : ∀ K, s.strainLabels K = D.model.strain.labels K
  groups : ∀ K, s.groups K = (Q.potential K).groupCount
  harmonics : ∀ K g, s.harmonics K (g.cast (groups K).symm) = (Q.potential K).groupHarmonics g
  shift : ∀ K g, s.shift K (g.cast (groups K).symm) = (Q.potential K).groupShift g
  strainCap : ∀ K g, scalarAt (s.group K (g.cast (groups K).symm) 0) w = (Q.potential K).groupStrain g
  gradCap : ∀ K g, scalarAt (s.group K (g.cast (groups K).symm) 1) w = (Q.potential K).groupGrad g
  kappa : ∀ K g, scalarAt (s.group K (g.cast (groups K).symm) 4) w = (Q.potential K).groupKappa g

variable (s : Operands P D.mesh.count) (w : s.certificate.witness) (h : s.Matches w.val Q)

private theorem cell_mem (K : Fin D.mesh.count) {r : Region P [R0]} (hr : r ∈ s.cellRegions K) :
    r ∈ s.regions :=
  List.mem_flatMap.mpr ⟨K, List.mem_finRange K, hr⟩

private theorem group_mem (K : Fin D.mesh.count) (g : Fin (s.groups K)) {r : Region P [R0]}
    (hr : r ∈ s.groupRegions K g) : r ∈ s.regions :=
  cell_mem s K (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, List.mem_finRange g, hr⟩))

private theorem reference_pad (box : CellBox) (f : CellPoly) (bound : f.deg ≤ d) :
    reference box (crossPad f bound) = reference box f.coef := by
  classical
  let e : Fin (f.deg+1) × Fin (f.deg+1) → Fin (d+1) × Fin (d+1) :=
    fun ij => (ij.1.castLE (by omega), ij.2.castLE (by omega))
  unfold reference crossPad collect
  simp only [map_sum, apply_ite MvPolynomial.C, map_zero, Finset.sum_mul, ite_mul, zero_mul]
  rw [← Fintype.sum_prod_type (fun ij : Fin (d+1) × Fin (d+1) =>
    ∑ u : Fin (f.deg+1) × Fin (f.deg+1), if ij = e u then
      MvPolynomial.C (f.coef u.1 u.2) * ref 0 box.r₁ box.r₂ ^ ij.1.val *
        ref 1 box.z₁ box.z₂ ^ ij.2.val else 0)]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun ij : Fin (f.deg+1) × Fin (f.deg+1) =>
    MvPolynomial.C (f.coef ij.1 ij.2) * ref 0 box.r₁ box.r₂ ^ ij.1.val *
      ref 1 box.z₁ box.z₂ ^ ij.2.val)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [Finset.sum_ite_eq', e]

private theorem trace_zero (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (data : ∀ i j, ∃ h : (D.model.vorticityGrad.comp K ι i j).deg ≤ s.degree K,
      tableCoeff (read (s.grad K ι i j) w.val) = crossPad (D.model.vorticityGrad.comp K ι i j) h)
    (zero : tableCoeff (read (trace fun i => s.grad K ι i i) w.val) = 0) :
    vorticityTracePoly D K ι = 0 := by
  have eq (i j : Fin (s.degree K + 1)) :
      (∑ a : Fin 3, tableCoeff (read (s.grad K ι a a) w.val) i j) = 0 := by
    have hz := congrFun (congrFun zero i) j
    rw [trace, tableCoeff, AssemblyGamma.NativeTensor.sum_eval, List.map_ofFn, List.sum_ofFn] at hz
    exact hz
  unfold vorticityTracePoly
  have pad (i : Fin 3) : reference (D.mesh.box K) (D.model.vorticityGrad.comp K ι i i).coef =
      reference (D.mesh.box K) (tableCoeff (read (s.grad K ι i i) w.val)) := by
    obtain ⟨hi, he⟩ := data i i
    rw [he, reference_pad]
  simp_rw [pad]
  unfold reference
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, eq, map_zero, zero_mul, zero_mul]

private theorem majorant_le (K : Fin D.mesh.count) (g : Fin (Q.potential K).groupCount)
    (grad : Bool) :
    (if grad then gradWaveSqBound D K (Q.potential K) g
      else strainWaveSqBound D K (Q.potential K) g) ≤
        scalarAt (s.majorant K (g.cast (h.groups K).symm) grad) w.val := by
  simp only [Operands.majorant, CellReductionPivot.finiteSum_eval, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, CellReductionPivot.power_eval, List.map_map, Finset.sum_map_toList,
    h.harmonics K g, h.shift K g]
  cases grad <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    strainWaveSqBound, gradWaveSqBound, strainEntryBound, gradEntryBound]
  all_goals
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    apply pow_le_pow_left₀
    · apply Finset.sum_nonneg
      intro m _
      unfold cellPolyBound
      positivity
    · apply Finset.sum_le_sum
      intro m _
      let ι := (m, (Q.potential K).groupShift g)
      first
      | obtain ⟨hab, eab⟩ := h.strain K ι a b
        obtain ⟨hba, eba⟩ := h.strain K ι b a
        rw [CellReductionPivot.binary_eval, CellReductionPivot.binary_eval, Arithmetic.scalar,
          Arithmetic.scalar, constant_eval]
        exact div_le_div_of_nonneg_right (add_le_add
          (normSum_bound _ _ _ hab eab) (normSum_bound _ _ _ hba eba)) (by norm_num)
      | obtain ⟨hab, eab⟩ := h.grad K ι a b
        exact normSum_bound _ _ _ hab eab

private theorem trace_of_pass (K : Fin D.mesh.count) (g : Fin (Q.potential K).groupCount)
    (ι : ℤ × ℤ) (hk : (Q.potential K).groupKappa g = Real.sqrt (7 / 2))
    (hr : s.traceRegion K (g.cast (h.groups K).symm) ι ∈ s.regions) :
    CoefficientChecks (vorticityTracePoly D K ι) 0 := by
  have test := weak_le s.regions w _ _ hr
  change scalarAt (binary .mul (equalIndicator (s.group K (g.cast (h.groups K).symm) 4)
    (sqrtRatMap 7 2)) (normSqSum (trace fun i => s.grad K ι i i))) w.val ≤
      scalarAt (constant 0) w.val at test
  norm_num [equalIndicator, CellReductionPivot.binary_eval, Arithmetic.scalar, h.kappa K g,
    sqrtRat_at, constant_eval, hk] at test
  rw [trace_zero s w K ι (h.grad K ι) (normSqSum_zero _ _ test)]
  exact coefficientChecks_iff.mpr rfl

include h in
theorem Operands.waveChecks (mesh : IsCellMesh D.mesh) : WaveChecks Q := by
  apply NativeWaveChecks.sound _ mesh
  refine ⟨?_, ?_, ?_⟩
  · intro K g
    refine ⟨fun o => ?_, trivial⟩
    let i := (Fintype.equivFin ((Q.potential K).groupHarmonics g)).symm (o 0)
    change 0 < memberMargin (i.val.2 = (Q.potential K).groupShift g)
    let j := g.cast (h.groups K).symm
    have mem : i.val ∈ s.harmonics K j := by simpa only [j, h.harmonics] using i.property
    have passed := flag_of_witness s.regions w (decide (i.val.2 = s.shift K j))
      (group_mem s K j (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨i.val, Finset.mem_toList.mpr mem, rfl⟩))))
    have hs : i.val.2 = (Q.potential K).groupShift g := by
      simpa only [j, h.shift] using of_decide_eq_true passed
    simp [memberMargin, hs]
  · intro K g
    apply weakMargins_of_nonneg
    intro i
    let j := g.cast (h.groups K).symm
    fin_cases i
    · apply sub_nonneg.mpr
      have test := weak_le s.regions w (s.majorant K j false) (power (s.group K j 0) 2)
        (group_mem s K j (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
      rw [CellReductionPivot.power_eval, h.strainCap K g] at test
      exact (majorant_le s w h K g false).trans test
    · apply sub_nonneg.mpr
      have test := weak_le s.regions w (s.majorant K j true) (power (s.group K j 1) 2)
        (group_mem s K j (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      rw [CellReductionPivot.power_eval, h.gradCap K g] at test
      exact (majorant_le s w h K g true).trans test
  · intro K g
    dsimp only
    intro hk m hm
    let j := g.cast (h.groups K).symm
    have mem : m ∈ (s.harmonics K j).image Prod.fst := by
      simpa only [j, h.harmonics] using hm
    have member (r : Region P [R0])
        (hr : r ∈ [s.traceRegion K j (m, s.shift K j),
          s.traceRegion K j (labelFlip (m, s.shift K j))]) : r ∈ s.regions :=
      group_mem s K j (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨m, Finset.mem_toList.mpr mem, hr⟩))
    have hs : s.shift K j = (Q.potential K).groupShift g := h.shift K g
    constructor
    · rw [← hs]
      exact trace_of_pass s w h K g _ hk (member _ List.mem_cons_self)
    · rw [← hs]
      exact trace_of_pass s w h K g _ hk (member _ (List.mem_cons_of_mem _ List.mem_cons_self))


include h in
theorem Operands.symmetric (mesh : IsCellMesh D.mesh) :
    ∀ K (α : D.model.strain.labels K), ∀ p ∈ (D.mesh.box K).rect,
      WeakMargins (fun ij : Fin 3 × Fin 3 =>
        -‖D.model.strain.planeValue D.mesh.box K α.val ij.1 ij.2 p -
          D.model.strain.planeValue D.mesh.box K α.val ij.2 ij.1 p‖ ^ 2) := by
  intro K α p hp
  apply weakMargins_of_nonneg
  rintro ⟨i,j⟩
  have mem : α.val ∈ s.strainLabels K := by rw [h.labels]; exact α.property
  have hr : s.symmetryRegion K α.val i j ∈ s.regions :=
    cell_mem s K (List.mem_append_right _ (List.mem_flatMap.mpr ⟨α.val, Finset.mem_toList.mpr mem,
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩))
  have le := weak_le s.regions w _ _ hr
  rw [constant_eval, Int.cast_zero] at le
  have z := normSqSum_zero (minus (s.strain K α.val i j) (s.strain K α.val j i)) w.val le
  obtain ⟨hij, eij⟩ := h.strain K α.val i j
  obtain ⟨hji, eji⟩ := h.strain K α.val j i
  have eq : tableCoeff (read (s.strain K α.val i j) w.val) =
      tableCoeff (read (s.strain K α.val j i) w.val) := by
    funext u v
    have atEntry := congrFun (congrFun z u) v
    rw [tableCoeff, minus, read_pairKernel, AssemblyGamma.NativeTensor.combine_eval, if_pos rfl] at atEntry
    exact sub_eq_zero.mp atEntry
  rw [eij,eji] at eq
  have evalEq := congrArg (fun c => AssemblyElimination.eval (D.mesh.box K) c p) eq
  rw [crossPad_eval, crossPad_eval] at evalEq
  have hz : 0 ≤ p.2 := (mesh.box_valid K).z_order.1.trans hp.2.1
  simp [CellMatField.planeValue, labelValueAt, hz, evalEq]
end
end AlpogeBuckmaster.Translation.AssemblyPotential.WaveProgram
