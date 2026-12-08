import Translation.OffsetEnclosureSpatialSound
import Translation.OffsetEnclosureAffineSpatial
import Auxiliary.OffsetEnclosureSpatial

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode ProfileField DefectFields Breakdown
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open MeasureTheory
open ShiftEnclosure (vectorTensor)
open InstantiationCandidate (Layout)
open private movingSpatialPart movingCentre movingTangent sumSpatial from Certificate.OffsetEnclosureSpatial
open private profile_from_velocity from Translation.OffsetEnclosureVelocity
noncomputable section

private def spatialInput (s : Layout n) (w : Tensor (Family s)) (q : Fin (count s) → ℝ)
    (t : ℝ) (y : Space) : Tuple Tensor (Family s :: Query s) :=
  .cons w (.cons (fun u => q (u 0)) (.cons (scalar t) (.cons (vectorTensor y) .nil)))

private theorem movingSpatialPart_eval (s : Layout n) (w : Tensor (Family s))
    (f : FieldSpec) (off : ℕ) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    let c := f.chart (shiftLayout s).chart
    let data := (ProfileField.extract (shiftLayout s).chart f off (.here : Slot [Family s] _)).eval
      (.cons w .nil)
    (movingSpatialPart s f off).eval (spatialInput s w q t y) =
      (profileSpatial c f.members).eval (hessianInputs c f.members data (fun u => q (u 0)) t y) := by
  intro c data
  unfold movingSpatialPart
  rw [TensorMap.pipeMaps_eval]
  rfl

set_option maxHeartbeats 900000 in
private theorem movingCentre_ae (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (symmetries : ProfileSymmetries) (q : Fin (count s) → ℝ) :
    let R := profile s (baseData s m w.val)
    let P := withOrigin (R.paramsAt q) R.centreOrigin
    let F := shapeInfoField P R.centre
    ∀ᵐ y : Space ∂volume, ∀ t : ℝ,
      DifferentiableAt ℝ (F t) y ∧
      (movingCentre s).eval (spatialInput s (velocityWitness s m w).val q t y) =
        spatialResult F (shapeHess P R.centre) t y := by
  intro R P F
  let l := shiftLayout s
  let a := velocityWitness s m w
  let v := centreWitness l.chart l.centre l.tangents l.arity a
  let z : Tensor (Vec (count s)) := fun u => q (u 0)
  have modes := symmetries _ _ v z
  have ch := profileSpatial_ae _ _ v z modes.1 modes.2
  have shape : movedShapeParams (l.centre.chart l.chart) l.centre.members v.val z = P := by
    dsimp only [P, R]
    rw [profile_from_velocity]
    rfl
  have model : (givenJets (l.centre.chart l.chart) l.centre.members v.val).model = R.centre := by
    dsimp only [R]
    rw [profile_from_velocity]
    rfl
  dsimp only at ch
  erw [shape, model] at ch
  filter_upwards [ch] with y h t
  unfold movingCentre
  exact ⟨(h t).1, (movingSpatialPart_eval s a.val l.centre (header l.chart) q t y).trans (h t).2⟩

set_option maxHeartbeats 900000 in
private theorem movingTangent_ae (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (symmetries : ProfileSymmetries) (q : Fin (count s) → ℝ) (i : Fin (count s)) :
    let R := profile s (baseData s m w.val)
    let P := withOrigin (R.paramsAt q) (R.tangentOrigin i)
    let F := shapeInfoField P (R.tangent i)
    ∀ᵐ y : Space ∂volume, ∀ t : ℝ,
      DifferentiableAt ℝ (F t) y ∧
      (movingTangent s i).eval (spatialInput s (velocityWitness s m w).val q t y) =
        spatialResult F (shapeHess P (R.tangent i)) t y := by
  intro R P F
  let l := shiftLayout s
  let j := i.cast l.arity.symm
  let f := l.tangents.get j
  let a := velocityWitness s m w
  let v := tangentWitness l.chart l.centre l.tangents l.arity a j
  let z : Tensor (Vec (count s)) := fun u => q (u 0)
  have modes := symmetries _ _ v z
  have ch := profileSpatial_ae _ _ v z modes.1 modes.2
  have shape : movedShapeParams (f.chart l.chart) f.members v.val z = P := by
    dsimp only [P, R]
    rw [profile_from_velocity]
    exact tangent_movedShape_eq l.chart l.centre l.tangents a.val z j
  have model : (givenJets (f.chart l.chart) f.members v.val).model = R.tangent i := by
    dsimp only [R]
    rw [profile_from_velocity]
    rfl
  dsimp only at ch
  erw [shape, model] at ch
  filter_upwards [ch] with y h t
  unfold movingTangent
  exact ⟨(h t).1, (movingSpatialPart_eval s a.val f (tangentOffset l.chart l.centre l.tangents j.val) q t y).trans (h t).2⟩

private theorem sum_finRange (f : Fin k → ℝ) : ((List.finRange k).map f).sum = ∑ i, f i := by
  erw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  rfl

set_option maxHeartbeats 1100000 in
/-- The parameter-dependent Cartesian profile jet is the sum of the moved
centre and all moved, weighted tangent jets on the common good set. -/
theorem movingSpatial_ae (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (symmetries : ProfileSymmetries) (q : Fin (count s) → ℝ) :
    let b := baseData s m w.val
    let R := profile s b
    ∀ᵐ y : Space ∂volume, ∀ t : ℝ,
      DifferentiableAt ℝ (R.field q t) y ∧
      (movingSpatial s).eval (fieldInput s b q t y) = spatialResult (R.field q) (R.secondDeriv q) t y := by
  intro b R
  filter_upwards [movingCentre_ae s m w symmetries q,
    ae_all_iff.2 (movingTangent_ae s m w symmetries q)] with y hc ht t
  have dsum : DifferentiableAt ℝ (fun z => ∑ i, q i •
      shapeInfoField (withOrigin (R.paramsAt q) (R.tangentOrigin i)) (R.tangent i) t z) y :=
    DifferentiableAt.fun_sum (fun i _ => ((ht i t).1).const_smul (q i))
  refine ⟨(hc t).1.fun_add dsum, ?_⟩
  unfold movingSpatial
  rw [TensorMap.pipeMaps_eval, velocityInputs_eval, ← velocityWitness_data s m w]
  have eval := sumSpatial_eval s (velocityWitness s m w).val q (scalar t) (vectorTensor y) (List.finRange (count s))
  dsimp only at eval
  let x := spatialInput s (velocityWitness s m w).val q t y
  have evalCentre : (movingCentre s).eval x = _ := (hc t).2
  have evalTangent (i : Fin (count s)) : (movingTangent s i).eval x = _ := (ht i t).2
  change (sumSpatial s (List.finRange (count s))).eval x = Tuple.cons (a := J3)
    (fun u => ((movingCentre s).eval x).get .here u +
      ((List.finRange (count s)).map fun i => q i * ((movingTangent s i).eval x).get .here u).sum)
    (Tuple.cons (a := H3) (fun u => ((movingCentre s).eval x).get (.next .here) u +
      ((List.finRange (count s)).map fun i => q i * ((movingTangent s i).eval x).get (.next .here) u).sum) .nil) at eval
  change (sumSpatial s (List.finRange (count s))).eval x = _
  rw [eval]
  simp_rw [evalCentre, evalTangent, spatialResult, Tuple.get, sum_finRange]
  simp only [ProfileShapeEntry.field, ProfileShapeEntry.secondDeriv, affineHessian]
  refine congrArg₂ (fun (J : Tensor J3) (H : Tensor H3) => Tuple.cons J (.cons H .nil)) ?_ rfl
  funext u
  exact (affineJacobian (R.paramsAt q) R.centreOrigin R.centre R.tangentOrigin R.tangent q t y
    (u 0) (u 1) (hc t).1 (fun i => (ht i t).1)).symm

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
