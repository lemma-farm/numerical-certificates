import Translation.ReductionActuatorPairing
import Auxiliary.OffsetEnclosureCandidate

namespace AlpogeBuckmaster.Translation.ReductionActuatorPairing
open NumericalCertificates RealNode Breakdown
open OffsetEnclosure (scalar scalarCoord)
open ShiftEnclosure (vectorTensor)
open private one from Translation.AppendBlock
open private dataMap_eval from Auxiliary.OffsetEnclosureCandidate
open private dataMap from Certificate.AppendBlock
open private costMoment from Certificate.ReductionActuatorPairing

noncomputable section

private theorem clamp_eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (fun _ : Coord [] => ∑ _ : Coord [],
      (Real.sqrt (t ^ 2) - Real.sqrt ((t - ((1 : ℤ) : ℝ)) ^ 2) + ((1 : ℤ) : ℝ)) / ((2 : ℤ) : ℝ)) = scalar t := by
  funext o
  simp [Coord, scalar, Real.sqrt_sq_eq_abs, abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2)]
  ring

theorem sample_eval (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m))
    (ε t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Space) :
    (sample s m).eval (.cons w (tests s ε t y)) = sampled s m w ε t y := by
  simp only [sample, TensorMap.pairMaps_eval, dataMap_eval]
  rw [one ((AppendBlock.prefixMap (width s) (blockWidth s m)).eval (.cons w .nil)),
    one ((AppendBlock.suffixMap (width s) (blockWidth s m)).eval (.cons w .nil))]
  exact congrArg (fun (p : Tensor R0) => Tuple.cons (baseData s m w) (.cons (packedBlock s m w)
    (.cons (scalar ε) (.cons p (.cons (vectorTensor y) .nil))))) (clamp_eq t ht)

theorem row_eval (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m))
    (i j : Fin (count s)) (ε t : ℝ) (y : Space) :
    (row s m i j).eval (sampled s m w ε t y) =
      .cons (polynomial s m w i j) (.cons (scalar (error s m w i j)) (.cons (scalar (cap s m w i j)) .nil)) := by
  let env := sampled s m w ε t y
  let read : ℕ → Tensor R0 := fun k =>
    (ShiftEnclosure.readAt (.next .here : Slot (Sample s m) (Block s m)) k).eval env
  have value (k : ℕ) : read k = scalar (ShiftEnclosure.packedEntry (packedBlock s m w) 0 k) :=
    funext (ShiftEnclosure.readAt_eval (.next .here : Slot (Sample s m) _) k env)
  change Tuple.cons (polynomial s m w i j)
    (.cons (read (offset s m i j+1)) (.cons (read (offset s m i j)) .nil)) = _
  rw [value, value]
  rfl

private theorem scalar_tuple (u : Tuple Tensor [R0]) :
    u = .cons (scalar (u.get .here scalarCoord)) .nil := by
  have h : u.get .here = scalar (u.get .here scalarCoord) :=
    funext fun o => congrArg _ (funext fun i => Fin.elim0 i)
  exact (one u).trans (congrArg (fun v => Tuple.cons v .nil) h)

theorem radiusInput_eval (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) :
    (radiusInput s).eval (.cons w .nil) = .cons (scalar (radius s w)) .nil :=
  scalar_tuple ((radiusInput s).eval (.cons w .nil))

theorem frameInput_eval (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (i j : Fin (count s)) :
    (frameInput s i j).eval (.cons w .nil) = .cons (scalar (target s w i j)) .nil :=
  scalar_tuple ((frameInput s i j).eval (.cons w .nil))

theorem geometry_eval (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m))
    (i j : Fin (count s)) (ε t : ℝ) (y : Space) :
    (geometry s m i j).eval (sampled s m w ε t y) =
      .cons (scalar (radius s (baseData s m w)))
        (.cons (scalar (target s (baseData s m w) i j)) .nil) := by
  rw [geometry, TensorMap.pipeMaps_eval]
  change ((radiusInput s).pairMaps (frameInput s i j)).eval (.cons (baseData s m w) .nil) = _
  rw [TensorMap.pairMaps_eval, radiusInput_eval s (baseData s m w), frameInput_eval s (baseData s m w) i j]
  rfl

private theorem costMoment_eval (c : Tensor (CellIntegral.Coeff m)) (e cap : Tensor R0) :
    (costMoment m).eval (.cons c (.cons e (.cons cap .nil))) =
      .cons (((CellIntegral.moment m).eval (.cons c .nil)).get .here) .nil := by
  rw [costMoment, TensorMap.pipeMaps_eval]
  change (CellIntegral.moment m).eval (.cons c .nil) = _
  exact one _

attribute [local irreducible] CellIntegral.moment polynomial radius target

set_option maxHeartbeats 160000 in
theorem costArgs_eval (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m))
    (i j : Fin (count s)) (ε t : ℝ) (y : Space) :
    (costArgs s m i j).eval (sampled s m w ε t y) =
      .cons (scalar (radius s (baseData s m w))) (.cons
        (((CellIntegral.moment m).eval (.cons (polynomial s m w i j) .nil)).get .here) (.cons
        (scalar (target s (baseData s m w) i j)) (.cons (scalar (error s m w i j)) (.cons
          (scalar (cap s m w i j)) (.cons (scalar ε) .nil))))) := by
  rw [costArgs]
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, geometry_eval s m w i j ε t y,
    row_eval s m w i j ε t y, costMoment_eval]
  rfl

end
end AlpogeBuckmaster.Translation.ReductionActuatorPairing
