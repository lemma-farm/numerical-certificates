import Translation.AssemblyGammaNativeModeProgram
import Translation.AssemblyGammaNativeCertificate
import Translation.AssemblyGammaNativeModeTables
import Translation.AssemblyGammaNativeProjection
import Translation.AssemblyGammaNativeColumnSlices

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open AssemblyElimination (positiveTable_pos)
open CellReductionCredit (constant scalarAt)
open CellReductionPivot (binary)
open private pairColumnMap_polynomial from Translation.AssemblyGammaNativeProgram
open private readColumn from Translation.AssemblyGammaNativeModeProgram
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 1000000
set_option hygiene false
set_option quotPrecheck false

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellMesh.decodeMesh FiniteLayout.withCharges

variable {P : TensorTy} {shift : RowShift.Layout n} {k width : ℕ}
variable {p : CellPlan n} (l : FiniteLayout P shift k) (v : p.Inputs P l.rowCount k)
variable (pr : NativeProjections P shift k) (K : Fin n)

private theorem readColumn_eq {q : ℕ} (A : Values P (ProjectionCoefficients k q)) (w : Tensor P)
    (g : Weight k) (c : Grad) :
    read (readColumn A g c) w =
      fun o => read A w (PlaneJoins.coeffCoord (finProdFinEquiv c) (finSumFinEquiv g) (o 0) (o 1)) := by
  funext o
  simp only [readColumn, NativeTensor.tabulate_eval, NativeTensor.entry_eval]

private theorem includeCost (ι : p.modes K) {r : Region P (NativeCertificate.Tests width)}
    (h : r ∈ modeCosts v K ι) : r ∈ nativeModeRegions l v pr K := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  exact ⟨ι, by simp, List.mem_append_left _ h⟩

private theorem includeActive (ι : p.modes K) (ha : ι.val ∈ gammaActiveLabels v K)
    {r : Region P (NativeCertificate.Tests width)}
    (h : r ∈ activeModeTests v K ι) : r ∈ nativeModeRegions l v pr K := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨ι, by simp, List.mem_append_right _ ?_⟩
  rw [ite_eq_left ha]
  exact List.mem_append_left _ h

private theorem includeResolved (ι : (shift.mesh.cells K).resolved)
    (hm : ι.val ∈ p.modes K) (ha : ι.val ∈ gammaActiveLabels v K) (hi : ι.val ∈ l.pairLabels)
    {r : Region P (NativeCertificate.Tests width)}
    (h : r ∈ resolvedModeTests l v pr K ι hm hi) : r ∈ nativeModeRegions l v pr K := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨⟨ι.val,hm⟩, by simp, List.mem_append_right _ ?_⟩
  rw [ite_eq_left ha]
  apply List.mem_append_right
  rw [dite_eq_left hi, dite_eq_left ι.property]
  exact h

private theorem includeOther (ι : p.modes K) (ha : ι.val ∈ gammaActiveLabels v K) (hi : ι.val ∈ l.pairLabels)
    (hr : ι.val ∉ (shift.mesh.cells K).resolved) (hb : ι.val ∉ (shift.mesh.cells K).band)
    {r : Region P (NativeCertificate.Tests width)}
    (h : r ∈ otherModeTests l v K ι hi) : r ∈ nativeModeRegions l v pr K := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨ι, by simp, List.mem_append_right _ ?_⟩
  rw [ite_eq_left ha]
  apply List.mem_append_right
  rw [dite_eq_left hi, dite_eq_right hr, ite_eq_left hb]
  exact h

private theorem includeZero (ι : l.pairLabels)
    (ha : ι.val ∉ gammaActiveLabels v K) (hb : ι.val ∉ (shift.mesh.cells K).band)
    {r : Region P (NativeCertificate.Tests width)} (h : r ∈ zeroModeTests l K ι) :
    r ∈ nativeModeRegions l v pr K := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨ι, by simp, (ite_eq_left (And.intro ha hb)).symm ▸ h⟩

private theorem checkedColumn {q q' : ℕ} (deg : q = q')
    (F : Values P (ProjectionCoefficients k q)) (G : Values P (ProjectionCoefficients k q'))
    (same : (deg ▸ F : Values P (ProjectionCoefficients k q')) = G)
    (w : Tensor P) (g : Weight k) (c : Grad)
    (h : TreeGauge.EntriesVanish (read (readColumn F g c) w)) :
    TreeGauge.EntriesVanish (fun o : Coord [q'+1,q'+1] =>
      @TreeCandidate.Program.read P (ProjectionCoefficients k q') G w
        (PlaneJoins.coeffCoord (finProdFinEquiv c) (finSumFinEquiv g) (o 0) (o 1))) := by
  subst q'
  subst G
  simpa only [readColumn_eq] using h

private theorem zero_of_checkedColumn {q : ℕ} (F : Values P (AssemblyElimination.PolyTensor q)) (w : Tensor P)
    (h : TreeGauge.EntriesVanish (read F w)) :
    tensorPolynomial (read F w) = 0 := by
  unfold tensorPolynomial
  simp only [h.at, physical, map_zero, zero_mul, Finset.sum_const_zero]

section
variable (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
variable {rangeWidth : Fin D.mesh.count → ℕ}
local notation "q" => (AssemblyCouplingPacked.decode (v.couplingLayout l w D same) w).pairing
local notation "parts" => v.blockTables l w D same
local notation "D₀" => l.withCharges w D same
local notation "L" => p.axes l w D same
local notation "A" => decodeAssembly L parts (AssemblyRows.cellActuatorModel D₀)
local notation "F" => l.profiles w D₀ same
local notation "Q" => pr.views l w D same
local notation "nativeCell" => fun K : Fin D.mesh.count => (K.cast (congrArg CellMesh.count same).symm : Fin n)

theorem checks_of_mode_tests (row : (RowShift.certificate shift).witness)
    (rowData : row.val = l.toLayout.rowData w) (mesh : IsCellMesh D.mesh)
    (B : ∀ K, Matrix (CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K) (Fin (rangeWidth K)) ℂ)
    (size : k+k ≤ width)
    (test : ∀ K r, r ∈ nativeModeRegions (width := width) l v pr K → NativeCertificate.Tested r w)
    (kept : ∀ K, AssemblyCellBlocks.Passes (AssemblyElimination.weakForm (rangeWidth K))
      (keptTable F K A (q K) (B K)))
    (source : ∀ K ι, ι ∈ D.mesh.band K → ∀ i j,
      reference (D.mesh.box K) ((bandFields L parts K).pairing ι i j) = (F).source K ι i j) :
    Checks A q F ((Q).decode w) (bandFields L parts) B (fun K => ((L).cell K).modes) := by
  have activeAt (K : Fin D.mesh.count) (ι : Label) (ha : ι ∈ (q K).gammaModes) :
      ι ∈ gammaActiveLabels v (nativeCell K) := by
    rwa [nativeActive_eq l w D same v K]
  have memMode (K : Fin D.mesh.count) (ι : Label) (ha : ι ∈ (q K).gammaModes) :
      ι ∈ p.modes (nativeCell K) :=
    (Finset.mem_filter.mp (activeAt K ι ha)).1
  refine ⟨kept, source, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K ι hi hb
    by_cases ha : ι ∈ (q K).gammaModes
    · exact Or.inl ha
    · right
      intro g c
      let J : Fin n := nativeCell K
      have ha' : ι ∉ gammaActiveLabels v J := by
        rw [nativeActive_eq l w D same v K]
        exact ha
      have hb' : ι ∉ (shift.mesh.cells J).band := by
        rw [← band_at_native l w D same K]
        exact hb
      let G := profileSlice l J ι (finProdFinEquiv c) g
      have included : NativeCertificate.vanish G ∈ zeroModeTests (width := width) l J ⟨ι,hi⟩ := by
        apply List.mem_map.mpr
        exact ⟨(g,c), by simp, rfl⟩
      have hist := NativeCertificate.vanish_sound G w
        (test J _ (includeZero l v pr J ⟨ι,hi⟩ ha' hb' included))
      have poly := profileSlice_poly l w D₀ same K ι (finProdFinEquiv c) g
      dsimp only at poly
      rw [Equiv.symm_apply_apply] at poly
      exact poly.symm.trans (zero_of_checkedColumn G w hist)
  · intro K ι hi ha
    let J : Fin n := nativeCell K
    have hm := memMode K ι.val ha
    let σ : (shift.mesh.cells J).resolved :=
      ⟨ι.val, Eq.mp (congrArg (ι.val ∈ ·) (resolved_at_native l w D same K)) ι.property⟩
    let N := nativeNormal l J ⟨ι.val,hi⟩ pr σ
    have axis := axis_at_native l w D same K row rowData
    refine normalEquations_of_native_checks (D := D₀) (R := l.decodeWithPins w D same) l w same Q K ι hi _ axis (mesh.box_valid K) ?_
    intro g c
    have ok : NativeCertificate.vanish (readColumn N g c) ∈
        resolvedModeTests (width := width) l v pr J σ hm hi := by
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨(g,c), by simp, rfl⟩
    have htest := NativeCertificate.vanish_sound (readColumn N g c) w
      (test J _ (includeResolved l v pr J σ hm (activeAt K ι.val ha) hi ok))
    exact checkedColumn (projectionDegree_eq l w D same K ι.val).symm N
      (gammaNormalMap (D := D₀) (R := l.decodeWithPins w D same) l J ⟨ι.val,hi⟩ Q K ι (shift.mesh.cells J).axis)
      (nativeNormal_eq l w D same K pr ι hi) w g c htest
  · intro K ι hi ha
    let J : Fin n := nativeCell K
    have hm := memMode K ι.val ha
    let σ : (shift.mesh.cells J).resolved :=
      ⟨ι.val, Eq.mp (congrArg (ι.val ∈ ·) (resolved_at_native l w D same K)) ι.property⟩
    let G := nativeResolved l J ⟨ι.val,hi⟩ pr σ
    let M := nativeMargin v J ⟨ι.val,hm⟩ G
    have testM := test J _ (includeResolved l v pr J σ hm (activeAt K ι.val ha) hi
      (show NativeCertificate.weakForm M ∈ resolvedModeTests l v pr J σ hm hi from by
        exact List.mem_append_left _ (List.mem_cons_self ..)))
    have evG := gammaResolvedMap_eval (D := D₀) (R := l.decodeWithPins w D same) l w same Q K ι hi _
      (axis_at_native l w D same K row rowData) (mesh.box_valid K)
    rw [← nativeResolved_eq l w D same K pr ι hi] at evG
    have evM := nativeMargin_eval l w D same v K ⟨ι.val,hm⟩ G _ evG
    have pass := NativeCertificate.weakForm_sound M w size testM
    unfold TreeCandidate.Program.read at pass
    rw [evM] at pass
    exact pass
  · intro K ι hi ha
    let J : Fin n := nativeCell K
    have hm := memMode K ι.val ha
    let σ : (shift.mesh.cells J).resolved :=
      ⟨ι.val, Eq.mp (congrArg (ι.val ∈ ·) (resolved_at_native l w D same K)) ι.property⟩
    let M := scalarVector (binary .sub (nativeCost v J ⟨ι.val,hm⟩ 6) (nativeWeight v J ⟨ι.val,hm⟩))
    have testM := test J _ (includeResolved l v pr J σ hm (activeAt K ι.val ha) hi
      (show NativeCertificate.weakTable M ∈ resolvedModeTests l v pr J σ hm hi from by
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have pass := NativeCertificate.weakTable_sound M w testM
    rw [scalarVector_read, CellReductionPivot.binary_eval, CellReductionPivot.Arithmetic.scalar,
      nativeStrainCost_eq l w D same v K, nativeWeight_eq l w D same v K] at pass
    exact pass
  · intro K ι hi ha hr hb
    let J : Fin n := nativeCell K
    have hm := memMode K ι ha
    have hr' : ι ∉ (shift.mesh.cells J).resolved := (resolved_at_native l w D same K) ▸ hr
    have hb' : ι ∉ (shift.mesh.cells J).band := (band_at_native l w D same K) ▸ hb
    let M := scalarVector (constant (P := P) (if nativeLeak v J ⟨ι,hm⟩ then 1 else 0))
    have testM := test J _ (includeOther l v pr J ⟨ι,hm⟩ (activeAt K ι ha) hi hr' hb'
      (show NativeCertificate.positive M ∈ otherModeTests l v J ⟨ι,hm⟩ hi from by
        simp [otherModeTests, M]))
    have pass := NativeCertificate.positive_sound M w testM
    have h := AssemblyElimination.positiveTable_pos ⟨_,pass⟩ 0
    change 0 < read M w (vecCoord (0 : Fin 1)) at h
    rw [scalarVector_read, CellReductionCredit.constant_eval] at h
    have checked : nativeLeak v J ⟨ι,hm⟩ = true := by
      by_contra hfalse
      norm_num [hfalse] at h
    exact (nativeLeak_iff l w D same v K ⟨ι,hm⟩).mp checked
  · intro K ι hi ha hr hb
    let J : Fin n := nativeCell K
    have hm := memMode K ι ha
    have hr' : ι ∉ (shift.mesh.cells J).resolved := (resolved_at_native l w D same K) ▸ hr
    have hb' : ι ∉ (shift.mesh.cells J).band := (band_at_native l w D same K) ▸ hb
    let G := gammaOtherMap l J ⟨ι,hi⟩
    let M := nativeMargin v J ⟨ι,hm⟩ G
    have testM := test J _ (includeOther l v pr J ⟨ι,hm⟩ (activeAt K ι ha) hi hr' hb'
      (show NativeCertificate.weakForm M ∈ otherModeTests l v J ⟨ι,hm⟩ hi from by
        simp [otherModeTests, M, G]))
    have evG := gammaOtherMap_eval (D := D₀) l w same K ⟨ι,hi⟩ (mesh.box_valid K)
    have evM := nativeMargin_eval l w D same v K ⟨ι,hm⟩ G _ evG
    have pass := NativeCertificate.weakForm_sound M w size testM
    unfold TreeCandidate.Program.read at pass
    rw [evM] at pass
    exact pass
  · intro K ι hi ha hr hb
    let J : Fin n := nativeCell K
    have hm := memMode K ι ha
    have hr' : ι ∉ (shift.mesh.cells J).resolved := (resolved_at_native l w D same K) ▸ hr
    have hb' : ι ∉ (shift.mesh.cells J).band := (band_at_native l w D same K) ▸ hb
    let M := scalarVector (binary .sub (nativeCost v J ⟨ι,hm⟩ 2) (nativeWeight v J ⟨ι,hm⟩))
    have testM := test J _ (includeOther l v pr J ⟨ι,hm⟩ (activeAt K ι ha) hi hr' hb'
      (show NativeCertificate.weakTable M ∈ otherModeTests l v J ⟨ι,hm⟩ hi from by
        simp [otherModeTests, M]))
    have pass := NativeCertificate.weakTable_sound M w testM
    rw [scalarVector_read, CellReductionPivot.binary_eval, CellReductionPivot.Arithmetic.scalar,
      nativeLeakCost_eq l w D same v K, nativeWeight_eq l w D same v K] at pass
    exact pass
  · intro K ι ha
    let J : Fin n := nativeCell K
    have hm := memMode K ι ha
    let M := scalarVector (nativeWeight v J ⟨ι,hm⟩)
    have testM := test J _ (includeActive l v pr J ⟨ι,hm⟩ (activeAt K ι ha)
      (show NativeCertificate.positive M ∈ activeModeTests v J ⟨ι,hm⟩ from by simp [M, activeModeTests]))
    have pass := NativeCertificate.positive_sound M w testM
    rw [scalarVector_read, nativeWeight_eq l w D same v K] at pass
    exact pass
  · intro K ι ha
    let J : Fin n := nativeCell K
    have hm := memMode K ι ha
    let M := nativeRealGram v J ⟨ι,hm⟩
    have testM := test J _ (includeActive l v pr J ⟨ι,hm⟩ (activeAt K ι ha)
      (show NativeCertificate.weakForm M ∈ activeModeTests v J ⟨ι,hm⟩ from by simp [M, activeModeTests]))
    have pass := NativeCertificate.weakForm_sound M w size testM
    unfold TreeCandidate.Program.read at pass
    rw [nativeRealGram_eval l w D same v K] at pass
    exact pass
  · intro K ι hi
    let J : Fin n := nativeCell K
    let M := scalarVector (nativeCost v J ⟨ι,hi⟩ 2)
    have testM := test J _ (includeCost l v pr J ⟨ι,hi⟩
      (show NativeCertificate.weakTable M ∈ modeCosts v J ⟨ι,hi⟩ from by simp [M, modeCosts]))
    have pass := NativeCertificate.weakTable_sound M w testM
    rw [scalarVector_read, nativeLeakCost_eq l w D same v K] at pass
    exact pass
  · intro K ι hi
    let J : Fin n := nativeCell K
    let M := scalarVector (nativeCost v J ⟨ι,hi⟩ 6)
    have testM := test J _ (includeCost l v pr J ⟨ι,hi⟩
      (show NativeCertificate.weakTable M ∈ modeCosts v J ⟨ι,hi⟩ from by simp [M, modeCosts]))
    have pass := NativeCertificate.weakTable_sound M w testM
    rw [scalarVector_read, nativeStrainCost_eq l w D same v K] at pass
    exact pass

end

end
end AlpogeBuckmaster.Translation.AssemblyGamma
