import Auxiliary.CellChargeBoundArguments
import Translation.FarFieldStrain
import Translation.FarFieldVort

namespace AlpogeBuckmaster.Translation.CellChargeBound

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellAnalysis (cylPoint)
open FarField (scalar scalarCoord vector complexVector)
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

attribute [local irreducible] Region.Mem TensorMap.eval FarFieldVort.mean FarFieldVort.wave
  FarFieldStrain.referenceSecants FarFieldStrain.referenceInputs

structure RowChecks (s : Layout P n) (c : TensorMap [P,R0,R0] [Vec 4])
    (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) : Prop where
  step_pos : 0 < ShiftEnclosure.packedEntry (shiftTable s w) 0 (ShiftEnclosure.offStep s.shift)
  curl_margin : 0 < chargeValue c w p 0 + ε
  strain : allPositive [[]] ((FarFieldStrain.referenceSecants s.shift).eval
    (FarFieldStrain.referenceInputs s.shift (shiftTable s w) (chargeValue c w p 0) ε σ
      (cylPoint p.1 θ p.2) seed))
  mean : allPositive [[]] (FarFieldVort.mean.eval
    (.cons (meanTable s w p) (.cons (complexVector v)
      (.cons (scalar (chargeValue c w p 1)) (.cons (scalar ε) .nil)))))
  wave : allPositive [[]] (FarFieldVort.wave.eval
    (.cons (hessianTable s w σ (cylPoint p.1 θ p.2)) (.cons (meanTable s w p)
      (.cons (scalar θ) (.cons (vector u) (.cons (scalar (chargeValue c w p 2)) (.cons (scalar ε) .nil)))))))

theorem rowChecks_of_charge_mem (s : Layout P n) (w : Tensor P) (K : Fin n)
    (c : TensorMap [P,R0,R0] [Vec 4]) (ε x z σ θ : ℝ)
    (seed : Space) (v : Fin 3 → ℂ) (u : Space)
    (pass : (rowAtCharge s K c).Mem w (tests ε (x,z) σ θ seed v u)) :
    RowChecks s c w ε (CellLeafQuery.point (CellLeafQuery.decodeBox (s.walls K) w) x z)
      σ θ seed v u := by
  let p := CellLeafQuery.point (CellLeafQuery.decodeBox (s.walls K) w) x z
  simp only [rowAtCharge, Region.inter_mem] at pass
  obtain ⟨hstep,hsign,hstrain,hmean,hwave⟩ := pass
  unfold Region.Mem at hstep hsign hstrain hmean hwave
  have hq := query_eval (s.walls K) w ε x z σ θ seed v u
  simp only [pipeMaps_eval, hq] at hsign hstrain hmean hwave
  have curlRead : (readCharge c 0).eval (env w ε p σ θ seed v u) =
      .cons (scalar (chargeValue c w p 0)) .nil :=
    readCharge_eval c w ε p σ θ seed v u 0
  have slack : (TensorMap.ret (.cons (.next .here) .nil) : TensorMap (Args P) [R0]).eval
    (env w ε p σ θ seed v u) = .cons (scalar ε) .nil := by
    unfold TensorMap.eval
    rfl
  change allPositive [[]] (curlSign.eval (((readCharge c 0).pairMaps
    (.ret (.cons (.next .here) .nil))).eval (env w ε p σ θ seed v u))) at hsign
  rw [pairMaps_eval, curlRead, slack] at hsign
  change allPositive [[]] (curlSign.eval (.cons (scalar (chargeValue c w p 0))
    (.cons (scalar ε) .nil))) at hsign
  rw [curlSign_eval] at hsign
  rw [stepArg_eval] at hstep
  rw [referenceArgs_eval] at hstrain
  rw [meanArgs_eval] at hmean
  rw [waveArgs_eval] at hwave
  change allPositive [[]] (.cons (scalar (ShiftEnclosure.packedEntry (shiftTable s w) 0
    (ShiftEnclosure.offStep s.shift))) .nil) at hstep
  exact ⟨hstep.1 scalarCoord, hsign.1 scalarCoord, hstrain, hmean, hwave⟩

theorem rowChecks_of_mem (s : Layout P n) (w : Tensor P) (K : Fin n)
    (i : {i // i ∈ (s.mesh.cells K).resolved}) (ε x z σ θ : ℝ)
    (seed : Space) (v : Fin 3 → ℂ) (u : Space)
    (pass : (rowAt s K i).Mem w (tests ε (x,z) σ θ seed v u)) :
    RowChecks s (s.charges K i) w ε (CellLeafQuery.point (CellLeafQuery.decodeBox (s.walls K) w) x z)
      σ θ seed v u :=
  rowChecks_of_charge_mem s w K (s.charges K i) ε x z σ θ seed v u pass

private theorem fold_mem {R : Region P Tests} (w : Tensor P) (x : Tuple Tensor Tests)
    (rs : List (Region P Tests)) (hR : R ∈ rs)
    (all : (rs.foldr Region.inter ⟨[], .ret .nil⟩).Mem w x) : R.Mem w x := by
  induction rs with
  | nil => cases hR
  | cons a rest ih =>
    have ha := (Region.inter_mem a _ w x).1 all
    rcases List.mem_cons.mp hR with rfl | hh
    · exact ha.1
    · exact ih hh ha.2

private theorem resolved_row_mem (I : Finset CellMesh.Key) (i : I) : i ∈ CellBoxReplay.labelList I := by
  have hi : i.val ∈ CellBoxReplay.keyList I := (Finset.mem_sort (α := ℤ ×ₗ ℤ) (· ≤ ·)).2 i.property
  exact List.mem_map.mpr ⟨⟨i.val, hi⟩, List.mem_attach _ _, Subtype.ext rfl⟩

theorem row_of_conclusion (s : Layout P n) (w : Tensor P) (x : Tuple Tensor Tests)
    (K : Fin n) (i : {i // i ∈ (s.mesh.cells K).resolved})
    (all : (certificate s).conclusion.Mem w x) : (rowAt s K i).Mem w x := by
  apply fold_mem w x (rows s) _ all
  apply List.mem_flatMap.mpr
  exact ⟨K, List.mem_finRange K, List.mem_map.mpr ⟨i, resolved_row_mem _ i, rfl⟩⟩

/-- The raw tables must be the ones used by the decoded reference,
the Hessian, the zero Fourier mode, and the selected charge row. -/
structure EvaluatorLinks (s : Layout P n) (w : Tensor P) (D : CellLayerData k C nE nM)
    (count : D.mesh.count = n) : Prop where
  box_eq : ∀ K : Fin D.mesh.count,
    CellLeafQuery.decodeBox (s.walls (K.cast count)) w = D.mesh.box K
  resolved_eq : ∀ K : Fin D.mesh.count, (s.mesh.cells (K.cast count)).resolved = D.mesh.resolved K
  given_eq : D.given = ShiftEnclosure.referenceAt s.shift (shiftTable s w)
  charges_eq : ∀ (K : Fin D.mesh.count) (i : {i // i ∈ (s.mesh.cells (K.cast count)).resolved})
    (p : ℝ × ℝ), p ∈ (D.mesh.box K).rect →
    let c := s.charges (K.cast count) i
    let ch := D.charges (some K)
    chargeValue c w p 0 = ch.curl i p ∧ chargeValue c w p 1 = ch.product i p ∧
      chargeValue c w p 2 = ch.gradient i p
  hessian_eq : ∀ (K : Fin D.mesh.count) (p : ℝ × ℝ), p ∈ (D.mesh.box K).rect → ∀ σ θ : ℝ,
    let y := cylPoint p.1 θ p.2
    hessianTable s w σ y = FarFieldVort.hessianTensor (DefectFields.hessian (D.givenHess σ y))
  mean_eq : ∀ (K : Fin D.mesh.count) (p : ℝ × ℝ), p ∈ (D.mesh.box K).rect →
    meanTable s w p = fun x => labelGrad D.azimuthOrder (0,0) (vorticityGradOf D.givenHess) p (x 0,x 1)

theorem checks_of_charge_pass (s : Layout P n) (w : Tensor P)
    (K : Fin n) (c : TensorMap [P,R0,R0] [Vec 4])
    (pass : IncludedAt w premise (rowAtCharge s K c)) (ε : ℝ) (he : 0 < ε)
    (p : ℝ × ℝ) (hp : p ∈ (CellLeafQuery.decodeBox (s.walls K) w).rect)
    (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    RowChecks s c w ε p σ θ seed v u := by
  obtain ⟨x,z,hxz⟩ := CellLeafQuery.exists_point _ hp
  let t := tests ε (x,z) σ θ seed v u
  have premise_ok : premise.Mem w t := by
    unfold Region.Mem
    change allPositive [[]] ((premise (P := P)).residuals.eval (.cons w t))
    unfold premise TensorMap.eval
    exact ⟨fun _ => he, trivial⟩
  exact hxz ▸ rowChecks_of_charge_mem s w K c ε x z σ θ seed v u (pass t premise_ok)

private theorem checks_of_passes (s : Layout P n) (w : Tensor P)
    (pass : ∀ x, (certificate s).premise.Mem w x → (certificate s).conclusion.Mem w x)
    (K : Fin n) (i : {i // i ∈ (s.mesh.cells K).resolved}) (ε : ℝ) (he : 0 < ε)
    (p : ℝ × ℝ) (hp : p ∈ (CellLeafQuery.decodeBox (s.walls K) w).rect)
    (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    RowChecks s (s.charges K i) w ε p σ θ seed v u :=
  checks_of_charge_pass s w K (s.charges K i) (fun x h => row_of_conclusion s w x K i (pass x h))
    ε he p hp σ θ seed v u

attribute [local irreducible] ShiftEnclosure.referenceAt FarFieldVort.meanArguments FarFieldVort.waveArguments

/-- The interior tests imply the three field inequalities in the
paper, for every resolved label and point of the closed rectangle. -/
theorem charges_valid_of_passes (s : Layout P n) (w : Tensor P)
    (pass : ∀ x, (certificate s).premise.Mem w x → (certificate s).conclusion.Mem w x)
    (D : CellLayerData k C nE nM) (count : D.mesh.count = n) (L : EvaluatorLinks s w D count) :
    ∀ K, IsChargeBound D.azimuthOrder (D.mesh.box K) (D.mesh.resolved K) D.given D.givenHess
      (D.charges (some K)) := by
  intro K
  let ch := D.charges (some K)
  have atPoint (i : ℤ × ℤ) (hi : i ∈ D.mesh.resolved K) (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
      ∃ j : {i // i ∈ (s.mesh.cells (K.cast count)).resolved},
        let c := s.charges (K.cast count) j
        (chargeValue c w p 0 = ch.curl i p ∧ chargeValue c w p 1 = ch.product i p ∧
          chargeValue c w p 2 = ch.gradient i p) ∧
        ∀ ε, 0 < ε → ∀ σ θ : ℝ, ∀ seed : Space, ∀ v : Fin 3 → ℂ, ∀ u : Space,
          RowChecks s c w ε p σ θ seed v u := by
    let j : {i // i ∈ (s.mesh.cells (K.cast count)).resolved} := ⟨i, (L.resolved_eq K).symm ▸ hi⟩
    refine ⟨j, L.charges_eq K j p hp, ?_⟩
    intro ε he σ θ seed v u
    exact checks_of_passes s w pass _ j ε he p ((L.box_eq K).symm ▸ hp) σ θ seed v u
  refine ⟨?_, ?_, ?_⟩
  · intro i hi p hp σ θ u
    obtain ⟨j, ⟨curl,_⟩, checks⟩ := atPoint i hi p hp
    let y := cylPoint p.1 θ p.2
    have hs := (checks 1 zero_lt_one σ θ 0 0 0).step_pos
    have sign : 0 ≤ ch.curl i p := by
      apply (nonnegative_iff_positive_slack _).2
      intro ε he
      rw [← curl]
      exact (checks ε he σ θ 0 0 0).curl_margin
    apply FarFieldStrain.strain_of_secants D.given σ y hs sign _ u
    intro seed ε he
    have test := (checks ε he σ θ seed 0 0).strain
    rw [FarFieldStrain.referenceSecants_eval, curl, ← L.given_eq] at test
    exact test
  · intro i hi p hp
    obtain ⟨j, ⟨_, product, _⟩, checks⟩ := atPoint i hi p hp
    let M (a b : Fin 3) := labelGrad D.azimuthOrder (0,0) (vorticityGradOf D.givenHess) p (a,b)
    apply (FarFieldVort.mean_iff_opBound M _).1
    intro v ε he
    have test := (checks ε he 0 0 0 v 0).mean
    rw [L.mean_eq K p hp, product] at test
    simpa only [FarFieldVort.meanArguments, M] using test
  · intro i hi p hp σ θ u
    obtain ⟨j, ⟨_, _, gradient⟩, checks⟩ := atPoint i hi p hp
    let y := cylPoint p.1 θ p.2
    let M (a b : Fin 3) := labelGrad D.azimuthOrder (0,0) (vorticityGradOf D.givenHess) p (a,b)
    apply (FarFieldVort.wave_iff_bound (D.givenHess σ y) M θ u _).1
    intro ε he
    have test := (checks ε he σ θ 0 0 u).wave
    rw [L.hessian_eq K p hp σ θ, L.mean_eq K p hp, gradient] at test
    simpa only [FarFieldVort.waveArguments, M, y] using test

theorem charges_valid_of_witness (s : Layout P n) (w : (certificate s).witness)
    (D : CellLayerData k C nE nM) (count : D.mesh.count = n) (L : EvaluatorLinks s w.val D count) :
    ∀ K, IsChargeBound D.azimuthOrder (D.mesh.box K) (D.mesh.resolved K) D.given D.givenHess
      (D.charges (some K)) :=
  charges_valid_of_passes s w.val w.property D count L

end
end AlpogeBuckmaster.Translation.CellChargeBound
