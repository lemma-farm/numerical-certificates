import Auxiliary.OffsetEnclosureTail
import Auxiliary.CellMesh
import Translation.OffsetEnclosure
import Translation.ReferenceInstantiationData

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open ShiftEnclosure (vectorTensor)
open private baseArgs_eval pull_mem from Translation.AppendBlock
open private dataMap pull from Certificate.AppendBlock
open private member_of_fold from Auxiliary.CellMesh
open private dataMap_eval from Auxiliary.OffsetEnclosureCandidate
open private scalarPositive_iff from Translation.Offset
noncomputable section

attribute [local irreducible] Region.Mem

/-- Retain the original candidate and all its tests on the complex prefix. -/
def baseWitness (s : Layout n) (m : ℕ) (w : (candidate s m).witness) : (ReductionCandidate.certificate s).witness := by
  refine ⟨baseData s m w.val, fun xs hp => ?_⟩
  have args := baseArgs_eval (a := baseWidth s) (b := blockWidth (count s) m) w.val xs
  have pre : (candidate s m).premise.Mem w.val xs := (pull_mem _ _ _ _ _ _ args).2 hp
  have pass := w.property xs pre
  simp only [candidate, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ args).1 pass.1

private theorem reductionPremise (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (x : Tuple Tensor (Tests s)) (he : ∀ o, 0 < x.get .here o) :
    (ReductionCandidate.certificate s).premise.Mem w x := by
  unfold ReductionCandidate.certificate AppendBlock.certificate
  apply (pull_mem _ _ _ _ _ _ (baseArgs_eval w x)).2
  unfold ReferenceInstantiation.certificate
  apply (pull_mem _ _ _ _ _ _ (baseArgs_eval _ x)).2
  unfold InstantiationCandidate.certificate AppendBlock.certificate
  apply (pull_mem _ _ _ _ _ _ (baseArgs_eval _ x)).2
  cases x with | cons ε xs =>
  unfold AdjointCandidate.certificate Region.Mem
  change (∀ o : Coord [], 0 < ε o) ∧ True
  exact ⟨he,trivial⟩

theorem checked (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (c : Region (Data s m) (Tests s)) (hc : c ∈ checks s m)
    (ε t : ℝ) (q : Fin (count s) → ℝ) (y : Space) (he : 0 < ε) :
    c.Mem w.val (testArgs s ε t q y) := by
  let x := testArgs s ε t q y
  have args := baseArgs_eval (a := baseWidth s) (b := blockWidth (count s) m) w.val x
  have pre : (candidate s m).premise.Mem w.val x :=
    (pull_mem _ _ _ _ _ _ args).2 (reductionPremise s (baseData s m w.val) x (fun _ => he))
  have pass := w.property x pre
  simp only [candidate, Region.inter_mem] at pass
  exact member_of_fold _ _ w.val x pass.2 c hc

theorem radius_positive (s : Layout n) (m : ℕ) (w : (candidate s m).witness) :
    0 < (profile s (baseData s m w.val)).matchRadius := by
  have h := checked s m w (radiusCheck s m) (by simp [checks]) 1 0 0 0 zero_lt_one
  unfold radiusCheck Region.Mem at h
  rw [TensorMap.pipeMaps_eval, sample_eval] at h
  have stage : (dataMap (radiusInput s) (SampleTests s m)).eval (sampled s m w.val 1 0 0 0) =
      (radiusInput s).eval (.cons (baseData s m w.val) .nil) := dataMap_eval _ _ _
  rw [stage, radiusInput_eval] at h
  exact h.1 scalarCoord

private theorem cost_eval (s : Layout n) (m row : ℕ) (w : Tensor (Data s m)) (ε t : ℝ)
    (q : Fin (count s) → ℝ) (y : Space) :
    (tailCostCheck s m row).Mem w (testArgs s ε t q y) ↔
      allPositive [[],[],[]] (tailCost (profile s (baseData s m w)).matchRadius
        (tailHeight s m w row) (tailBound s m w row) ε) := by
  unfold tailCostCheck Region.Mem
  simp only [TensorMap.pipeMaps_eval, sample_eval, tailScalars_eval]
  rfl

theorem farDefect_nonneg (s : Layout n) (m : ℕ) (w : (candidate s m).witness) :
    0 ≤ tailBound s m w.val 0 := by
  apply (nonnegative_iff_positive_slack _).2
  intro ε he
  have h := (cost_eval s m 0 w.val ε 0 0 0).1
    (checked s m w (tailCostCheck s m 0) (by simp [checks]) ε 0 0 0 he)
  rw [tailCost_eval] at h
  exact h.2.1 scalarCoord

private def adjointWitness (s : Layout n) (m : ℕ) (w : (candidate s m).witness) :
    (AdjointShape.certificate (adjointLayout s)).witness :=
  let ref := AppendBlock.baseWitness (ReferenceInstantiation.certificate s)
    (AdjointLinks.coefficientBlock (count s)) (baseWitness s m w)
  let inst := ReferenceInstantiation.baseWitness s ref
  AdjointCandidate.adjointWitness s.base (InstantiationCandidate.baseWitness s inst)

private theorem adjointWitness_data (s : Layout n) (m : ℕ) (w : (candidate s m).witness) :
    (adjointWitness s m w).val =
      AdjointCandidate.adjointData s.base (adjointPrefix s (baseData s m w.val)) := by
  have h : adjointPrefix s (baseData s m w.val) =
      InstantiationCandidate.baseData s (ReferenceInstantiation.baseData s
        (AppendBlock.baseData (ReductionCandidate.linksWidth s) (baseData s m w.val))) := by
    simp only [adjointPrefix, adjointInput, instantiationInput]
    rfl
  rw [h]
  rfl

theorem adjointAgreement (s : Layout n) (m : ℕ) (w : (candidate s m).witness) (j : Fin (count s))
    (hj : (shiftLayout s).adjoint j = true)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (f : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs f.val) :
    ProfileField.AgreesWithPaper (adjointLayout s).chart ((adjointLayout s).members j)
      (AdjointShape.fieldData (adjointLayout s)
        (AdjointCandidate.adjointData s.base (adjointPrefix s (baseData s m w.val))) j) := by
  have active : j ∈ AdjointShape.activeSet (adjointLayout s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  let A := AdjointShape.fieldWitness (adjointLayout s) (adjointWitness s m w) j active
  have hA := agree _ _ A
  change ProfileField.AgreesWithPaper _ _ (AdjointShape.fieldData (adjointLayout s) (adjointWitness s m w).val j) at hA
  rwa [adjointWitness_data] at hA

/-- A packed adjoint row supplies the exact field and both checked tail
residuals on the common profile radius. -/
def adjointTail (s : Layout n) (m : ℕ) (w : (candidate s m).witness) (j : Fin (count s))
    (hj : (shiftLayout s).adjoint j = true)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (f : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs f.val) :
    TailChecks (Set.univ : Set Unit) (profile s (baseData s m w.val)).matchRadius
      (tailBound s m w.val j.val.succ) (fun _ =>
        shapeInfoField (adjoints s (baseData s m w.val)).params ((adjoints s (baseData s m w.val)).field j)) := by
  let r := (profile s (baseData s m w.val)).matchRadius
  let h := tailHeight s m w.val j.val.succ
  let b := tailBound s m w.val j.val.succ
  let F := shapeInfoField (adjoints s (baseData s m w.val)).params ((adjoints s (baseData s m w.val)).field j)
  let row := adjointCheck s m j
  have hrow : row ∈ checks s m := by
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩, rfl⟩))
  have passed (ε t : ℝ) (y : Space) (he : 0 < ε) :=
    (Region.inter_mem _ _ _ _).1 (checked s m w row hrow ε t 0 y he)
  refine ⟨h,?_,?_⟩
  · intro _ _ t _ y hy ε he
    have correspondence := adjointAgreement s m w j hj agree
    have positive (e : ℝ) (hp : 0 < e) :
        0 < ((‖y‖-r+|‖y‖-r|)/2) * tailAt (vectorTensor (F t y)) ‖y‖ r h 0 + e := by
      have test := (passed e t y hp).2
      unfold exteriorCheck Region.Mem at test
      simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, sample_eval,
        adjointValue_eval s m w.val j correspondence, tailScalars_eval] at test
      have p := (scalarPositive_iff _).1 test scalarCoord
      change 0 < (exteriorResidual.eval (.cons (vectorTensor (F t y)) (.cons (scalar r) (.cons (scalar ‖y‖)
        (.cons (scalar h) (.cons (scalar b) (.cons (scalar e) .nil))))))).get .here scalarCoord at p
      rwa [exteriorResidual_eval] at p
    have product := (nonnegative_iff_positive_slack _).2 positive
    have sign : 0 < (‖y‖-r+|‖y‖-r|)/2 :=
      div_pos (add_pos (sub_pos.mpr hy) (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hy)))) (by norm_num)
    have margin : 0 ≤ tailAt (vectorTensor (F t y)) ‖y‖ r h 0 := by
      by_contra! neg
      exact (not_lt_of_ge product) (mul_neg_of_pos_of_neg sign neg)
    simpa only [tailAt_eval, add_zero] using add_pos_of_nonneg_of_pos margin he
  · intro ε he
    exact (cost_eval s m j.val.succ w.val ε 0 0 0).1 (passed ε 0 0 he).1

/-- The certified adjoint tail is integrated over the full period outside the
matching sphere from the same profile prefix. -/
theorem farAdjoint_of_witness (s : Layout n) (m : ℕ) (w : (candidate s m).witness) (j : Fin (count s))
    (hj : (shiftLayout s).adjoint j = true)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (f : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs f.val) :
    0 ≤ tailBound s m w.val j.val.succ ∧
      periodLIntegral (fun t y => if (profile s (baseData s m w.val)).matchRadius < ‖y‖ then
        ‖shapeInfoField (adjoints s (baseData s m w.val)).params
          ((adjoints s (baseData s m w.val)).field j) t y‖ ^ 2 else 0) ≤
        ENNReal.ofReal ((tailBound s m w.val j.val.succ)^2) :=
  let h := adjointTail s m w j hj agree
  ⟨h.bound_nonneg, h.exterior_energy (radius_positive s m w) (Set.mem_univ ())⟩

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
