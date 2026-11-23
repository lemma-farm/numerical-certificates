import Certificate.OffsetEnclosureSpatial
import Translation.ProfileJacobianMembers
import Translation.OffsetEnclosureVelocity

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode ProfileField DefectFields Breakdown
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open FourierReference VelocityHessian MeasureTheory
open InstantiationCandidate (Layout)
open private fixedSpatial from Certificate.OffsetEnclosureSpatial
open private velocityCoefficientData from Certificate.OffsetEnclosureFields
open private profile_from_velocity move_zero from Translation.OffsetEnclosureVelocity
noncomputable section

/-- At almost every point the finite individual field jet is the Cartesian
Jacobian and the paper Hessian. The knot mask has no effect on this equality. -/
theorem profileSpatial_ae (c : Chart) (rs : List Member) (w : (ProfileField.certificate c rs).witness)
    (q : Tensor (Vec c.parameters))
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ∀ᵐ y : Space ∂volume, ∀ t : ℝ,
      DifferentiableAt ℝ (shapeInfoField P D t) y ∧
      (profileSpatial c rs).eval (hessianInputs c rs w.val q t y) =
        .cons (fun u : Coord [3,3] => jacobian (shapeInfoField P D) t y (u 0) (u 1))
          (.cons (fun u : Coord [3,3,3] => hessian (shapeHess P D t y) (u 0) (u 1) (u 2)) .nil) := by
  intro P D
  filter_upwards [givenJacobianMap_ae_tensor c rs w q conj flip,
    VelocityChart.ae_knotZeroHess_eq P D, VelocityChart.ae_awayFromMirrorKnots P D] with y hJ hH hn t
  refine ⟨differentiableAt_shapeInfoField_of_members c rs w q t y conj flip hn, ?_⟩
  rw [profileSpatial, TensorMap.pairMaps_eval, hJ t,
    givenHessianMap_eval_of_reps c rs w q t y (representativeHessians c rs w q) conj flip]
  change Tuple.cons (F := Tensor) (a := J3) _ (Tuple.cons (F := Tensor) (a := H3)
    (fun u : Coord [3,3,3] => knotZeroHess P D t y (unitVector (u 1)) (unitVector (u 2)) (u 0)) .nil) = _
  rw [hH t]
  rfl

theorem fixedSpatial_eval (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (f : FieldSpec) (off : ℕ) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    let l := shiftLayout s
    let c := f.chart l.chart
    let data := (ProfileField.extract l.chart f off (.here : Slot [Family s] _)).eval
      (.cons (familyData s w) .nil)
    (fixedSpatial s f off).eval (fieldInput s w q t y) =
      (profileSpatial c f.members).eval (hessianInputs c f.members data (fun _ => 0) t y) := by
  intro l c data
  let x := fieldInput s w q t y
  let extracts := velocityCoefficientData s f off
  let values := profileSpatial c f.members
  let localInput := hessianInputs c f.members data (fun _ => 0) t y
  have input_eq : extracts.eval ((velocityInputs s).eval x) = localInput :=
    (congrArg extracts.eval (velocityInputs_eval s w q t y)).trans rfl
  change ((velocityInputs s).pipeMaps (extracts.pipeMaps values)).eval x = _
  calc
    _ = (extracts.pipeMaps values).eval ((velocityInputs s).eval x) := TensorMap.pipeMaps_eval _ _ _
    _ = values.eval (extracts.eval ((velocityInputs s).eval x)) := TensorMap.pipeMaps_eval _ _ _
    _ = values.eval localInput := congrArg values.eval input_eq

/-- The two Fourier identities used by the member derivative proofs. -/
def ProfileSymmetries : Prop :=
  ∀ (c : Chart) (rs : List Member) (w : (ProfileField.certificate c rs).witness) (q : Tensor (Vec c.parameters)),
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ConjugateKeys P D ∧ FlipKeys P D

def spatialResult (F : ℝ → Space → Space) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (t : ℝ) (y : Space) : Tuple Tensor [J3,H3] :=
  .cons (fun u => jacobian F t y (u 0) (u 1)) (.cons (fun u => hessian (H t y) (u 0) (u 1) (u 2)) .nil)

set_option maxHeartbeats 900000 in
theorem centreSpatial_ae (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (symmetries : ProfileSymmetries) (q : Fin (count s) → ℝ) :
    let b := baseData s m w.val
    let R := profile s b
    ∀ᵐ y : Space ∂volume, ∀ t : ℝ,
      DifferentiableAt ℝ (centreProfile R t) y ∧
      (centreSpatial s).eval (fieldInput s b q t y) =
        spatialResult (centreProfile R) (shapeHess (withOrigin R.params R.centreOrigin) R.centre) t y := by
  intro b R
  let l := shiftLayout s
  let a := velocityWitness s m w
  let v := centreWitness l.chart l.centre l.tangents l.arity a
  have modes := symmetries _ _ v 0
  have ch := profileSpatial_ae _ _ v 0 modes.1 modes.2
  have shape : movedShapeParams (l.centre.chart l.chart) l.centre.members v.val 0 = withOrigin R.params R.centreOrigin := by
    change movedShapeParams _ _ _ (fun _ => 0) = _
    rw [move_zero]
    dsimp only [R, b]
    rw [profile_from_velocity]
    rfl
  have model : (givenJets (l.centre.chart l.chart) l.centre.members v.val).model = R.centre := by
    dsimp only [R, b]
    rw [profile_from_velocity]
    rfl
  dsimp only at ch
  erw [shape, model] at ch
  filter_upwards [ch] with y hy t
  unfold centreSpatial
  have eq := fixedSpatial_eval s b l.centre (header l.chart) q t y
  dsimp only at eq
  erw [← velocityWitness_data s m w] at eq
  exact ⟨(hy t).1, eq.trans (hy t).2⟩

set_option maxHeartbeats 900000 in
theorem tangentSpatial_ae (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (symmetries : ProfileSymmetries) (i : Fin (count s)) (q : Fin (count s) → ℝ) :
    let b := baseData s m w.val
    let R := profile s b
    ∀ᵐ y : Space ∂volume, ∀ t : ℝ,
      DifferentiableAt ℝ (tangentProfile R i t) y ∧
      (tangentSpatial s i).eval (fieldInput s b q t y) =
        spatialResult (tangentProfile R i) (shapeHess (withOrigin R.params (R.tangentOrigin i)) (R.tangent i)) t y := by
  intro b R
  let l := shiftLayout s
  let j := i.cast l.arity.symm
  let f := l.tangents.get j
  let a := velocityWitness s m w
  let v := tangentWitness l.chart l.centre l.tangents l.arity a j
  have modes := symmetries _ _ v 0
  have ch := profileSpatial_ae _ _ v 0 modes.1 modes.2
  have shape : movedShapeParams (f.chart l.chart) f.members v.val 0 = withOrigin R.params (R.tangentOrigin i) := by
    have phase := tangent_movedShape_eq l.chart l.centre l.tangents a.val (fun _ => 0) j
    dsimp only at phase
    dsimp only [R, b]
    rw [profile_from_velocity]
    refine phase.trans ?_
    erw [move_zero]
    rfl
  have model : (givenJets (f.chart l.chart) f.members v.val).model = R.tangent i := by
    dsimp only [R, b]
    rw [profile_from_velocity]
    rfl
  dsimp only at ch
  erw [shape, model] at ch
  filter_upwards [ch] with y hy t
  unfold tangentSpatial
  have eq := fixedSpatial_eval s b f (tangentOffset l.chart l.centre l.tangents j.val) q t y
  dsimp only at eq
  erw [← velocityWitness_data s m w] at eq
  exact ⟨(hy t).1, eq.trans (hy t).2⟩

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
