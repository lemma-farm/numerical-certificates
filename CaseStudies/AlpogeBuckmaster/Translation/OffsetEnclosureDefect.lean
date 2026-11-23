import Translation.OffsetEnclosureFields
import Translation.OffsetEnclosureEntry
import Translation.OffsetEnclosureTailAE

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown
open InstantiationCandidate (Layout)
open ShiftEnclosure (vectorTensor packedEntry)
open PotentialEntry (read)
open private dataMap from Certificate.AppendBlock
open private one baseArgs_eval pull_mem from Translation.AppendBlock
open private dataMap_eval from Auxiliary.OffsetEnclosureCandidate
open private reductionPremise cost_eval from Translation.OffsetEnclosureCandidate
open private scalarPositive_iff from Translation.Offset
open private shiftWitness from Translation.OffsetEnclosureFields
open private projectedQuery from Certificate.OffsetEnclosureDefect
noncomputable section

attribute [local irreducible] Region.Mem

def withoutDefect (s : Layout n) (m : ℕ) (field : TensorMap (FieldInputs s) [Vec 3])
    (w : (withDefectTail s m field).witness) : (candidate s m).witness :=
  ⟨w.val, fun xs hp => ((Region.inter_mem _ _ _ _).1 (w.property xs hp)).1⟩

def defectDomain (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) : Set (Fin (count s) → ℝ) :=
  let a := shiftLayout s
  let v := read (shiftInput s) w
  Parameters.domain (ShiftEnclosure.adjoints a)
    (fun i => packedEntry v (ShiftEnclosure.offRadius a) i.val)
    (fun i => packedEntry v (ShiftEnclosure.offScale a) i.val)
    (packedEntry v 0 ScalarField.stiffRadius.column)

/-- The exterior test projects onto the parameter domain installed by the
same shift table in the paper data. -/
theorem defectDomain_eq_parameters (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (d : ExtendedCertificateData (count s)) :
    defectDomain s w = (ShiftEnclosure.withParameters (shiftLayout s)
      (InstantiationCandidate.shiftTable s (ReductionCandidate.core s w)) d).params := by
  unfold defectDomain
  rw [shiftInput_read]
  rfl

def defectAt (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (f : TensorMap (FieldInputs s) [Vec 3]) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) : Space :=
  DefectFields.asSpace ((f.eval (fieldInput s w q t y)).get .here)

private theorem domain_seed (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (q : Fin (count s) → ℝ) (hq : q ∈ defectDomain s (baseData s m w.val)) :
    ∃ z : Fin (count s) → ℝ,
      ((ShiftEnclosure.projectSeed (shiftLayout s)).eval
          (.cons (read (shiftInput s) (baseData s m w.val)) (.cons (fun u => z (u 0)) .nil))).get .here =
        fun u => q (u 0) := by
  let v := shiftWitness s m w
  have hv : read (shiftInput s) (baseData s m w.val) = v.val := by
    rw [shiftInput_read]
    rfl
  change q ∈ defectDomain s (baseData s m w.val) at hq
  unfold defectDomain at hq
  rw [hv, ← ShiftEnclosure.range_projectSeed (shiftLayout s) v] at hq
  obtain ⟨z, hz⟩ := hq
  rw [hv]
  refine ⟨z,funext fun u => ?_⟩
  have eta : vecCoord (u 0) = u := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
  let selected := ((ShiftEnclosure.projectSeed (shiftLayout s)).eval
    (.cons v.val (.cons (fun u => z (u 0)) .nil))).get .here
  change selected u = q (u 0)
  exact (congrArg selected eta.symm).trans (congrFun hz (u 0))

private theorem defectFieldInputs_eval (s : Layout n) (m : ℕ) (w : Tensor (Data s m))
    (z q : Fin (count s) → ℝ) (ε t : ℝ) (y : Space)
    (hq : ((ShiftEnclosure.projectSeed (shiftLayout s)).eval
          (.cons (read (shiftInput s) (baseData s m w)) (.cons (fun u => z (u 0)) .nil))).get .here =
        fun u => q (u 0)) :
    (defectFieldInputs s m).eval (sampled s m w ε t z y) = fieldInput s (baseData s m w) q t y := by
  let env := sampled s m w ε t z y
  let selected := (ShiftEnclosure.projectSeed (shiftLayout s)).eval
    (.cons (read (shiftInput s) (baseData s m w)) (.cons (fun u => z (u 0)) .nil))
  have projected : (projectedQuery s m).eval env = selected := by
    unfold projectedQuery
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    have hs : (dataMap (shiftInput s) (SampleTests s m)).eval env =
        .cons (read (shiftInput s) (baseData s m w)) .nil := (dataMap_eval _ _ _).trans (one _)
    rw [hs]
    rfl
  unfold defectFieldInputs
  rw [TensorMap.pairMaps_eval, TensorMap.pairMaps_eval]
  change ((Tuple.cons (baseData s m w) .nil).append ((projectedQuery s m).eval env)).append
    (.cons (scalar t) (.cons (vectorTensor y) .nil)) = _
  rw [projected, one selected, show selected.get .here = _ from hq]
  rfl

private theorem defectCost_mem (s : Layout n) (m : ℕ) : tailCostCheck s m 0 ∈ checks s m :=
  List.mem_cons_of_mem _ List.mem_cons_self

set_option maxHeartbeats 1000000 in
/-- A finite defect evaluator tested under the shared parameter projection
supplies all exterior tests and the independently checked energy cost. -/
def defectTail (s : Layout n) (m : ℕ) (field : TensorMap (FieldInputs s) [Vec 3])
    (w : (withDefectTail s m field).witness) :
    TailChecks (defectDomain s (baseData s m w.val))
      (profile s (baseData s m w.val)).matchRadius (tailBound s m w.val 0)
      (defectAt s (baseData s m w.val) field) := by
  let base := withoutDefect s m field w
  let r := (profile s (baseData s m w.val)).matchRadius
  let b := tailBound s m w.val 0
  let h := tailHeight s m w.val 0
  let F := defectAt s (baseData s m w.val) field
  refine ⟨h,?_,?_⟩
  · intro q hq t _ y hy ε he
    have admitted : q ∈ defectDomain s (baseData s m base.val) := hq
    obtain ⟨z, projected⟩ := domain_seed s m base q admitted
    have positive (e : ℝ) (hp : 0 < e) :
        0 < ((‖y‖-r+|‖y‖-r|)/2) * tailAt (vectorTensor (F q t y)) ‖y‖ r h 0 + e := by
      let xs := testArgs s e t z y
      have args := baseArgs_eval (a := baseWidth s) (b := blockWidth (count s) m) w.val xs
      have pre : (withDefectTail s m field).premise.Mem w.val xs :=
        (pull_mem _ _ _ _ _ _ args).2 (reductionPremise s (baseData s m w.val) xs (fun _ => hp))
      have test := ((Region.inter_mem _ _ _ _).1 (w.property xs pre)).2
      have fval : field.eval (fieldInput s (baseData s m w.val) q t y) =
          .cons (vectorTensor (F q t y)) .nil := by
        rw [one (field.eval (fieldInput s (baseData s m w.val) q t y))]
        congr 1
        exact (vectorTensor_asSpace _).symm
      unfold defectCheck exteriorCheck Region.Mem at test
      simp only [xs, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, sample_eval, tailScalars_eval,
        defectFieldInputs_eval s m w.val z q e t y projected, fval] at test
      have p := (scalarPositive_iff _).1 test scalarCoord
      change 0 < (exteriorResidual.eval (.cons (vectorTensor (F q t y)) (.cons (scalar r) (.cons (scalar ‖y‖)
        (.cons (scalar h) (.cons (scalar b) (.cons (scalar e) .nil))))))).get .here scalarCoord at p
      rwa [exteriorResidual_eval] at p
    have product := (nonnegative_iff_positive_slack _).2 positive
    have sign : 0 < (‖y‖-r+|‖y‖-r|)/2 :=
      div_pos (add_pos (sub_pos.mpr hy) (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hy)))) (by norm_num)
    have margin : 0 ≤ tailAt (vectorTensor (F q t y)) ‖y‖ r h 0 := by
      by_contra! neg
      exact (not_lt_of_ge product) (mul_neg_of_pos_of_neg sign neg)
    simpa only [tailAt_eval, add_zero] using add_pos_of_nonneg_of_pos margin he
  · intro ε he
    have cost := checked s m base (tailCostCheck s m 0) (defectCost_mem s m) ε 0 0 0 he
    change (tailCostCheck s m 0).Mem w.val (testArgs s ε 0 0 0) at cost
    exact (cost_eval s m 0 w.val ε 0 0 0).1 cost

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
