import Translation.OffsetEnclosureFields
import Translation.ProfileTimeAffine
import Translation.DefectFields

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open ProfileField
open ShiftEnclosure (vectorTensor)
open private one from Translation.AppendBlock
open private velocityPart velocityCoefficientData from Certificate.OffsetEnclosureFields
noncomputable section

private theorem velocityPart_eval (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (f : FieldSpec) (off : ℕ) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    let c := f.chart (shiftLayout s).chart
    let data := (ProfileField.extract (shiftLayout s).chart f off
      (.here : Slot [Family s] _)).eval (.cons (familyData s w) .nil)
    let input : Tuple Tensor [ProfileField.Data c f.members,Vec c.parameters,R0,Vec 3] :=
      .cons data (.cons (fun _ => 0) (.cons (scalar t) (.cons (vectorTensor y) .nil)))
    (velocityPart s f off).eval (fieldInput s w q t y) =
      ((ProfileField.evaluate c f.members).eval input).append ((ProfileTime.evaluate c f.members).eval input) := by
  intro c data input
  let env := fieldInput s w q t y
  let values := ProfileField.evaluate c f.members
  let times := ProfileTime.evaluate c f.members
  let extracts := velocityCoefficientData s f off
  have hInputs : extracts.eval ((velocityInputs s).eval env) = input := by
    refine (congrArg extracts.eval (velocityInputs_eval s w q t y)).trans ?_
    rfl
  change ((velocityInputs s).pipeMaps (extracts.pipeMaps (values.pairMaps times))).eval env = _
  calc
    _ = (extracts.pipeMaps (values.pairMaps times)).eval ((velocityInputs s).eval env) :=
      TensorMap.pipeMaps_eval _ _ _
    _ = (values.pairMaps times).eval (extracts.eval ((velocityInputs s).eval env)) :=
      TensorMap.pipeMaps_eval _ _ _
    _ = (values.pairMaps times).eval input := congrArg _ hInputs
    _ = _ := TensorMap.pairMaps_eval _ _ _

private theorem fieldJet_at_zero (c : Chart) (rs : List Member) (w : (ProfileField.certificate c rs).witness)
    (agree : AgreesWithPaper c rs w.val) (t : ℝ) (y : Space) :
    let z : Tensor (Vec c.parameters) := fun _ => 0
    let F := shapeInfoField (movedShapeParams c rs w.val z) (givenJets c rs w.val).model
    let input : Tuple Tensor [ProfileField.Data c rs,Vec c.parameters,R0,Vec 3] :=
      .cons w.val (.cons z (.cons (scalar t) (.cons (vectorTensor y) .nil)))
    ((ProfileField.evaluate c rs).eval input).append ((ProfileTime.evaluate c rs).eval input) =
      .cons (vectorTensor (F t y)) (.cons (vectorTensor (timeDeriv F t y)) .nil) := by
  intro z F input
  have coord (u : Coord [3]) : vecCoord (u 0) = u := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
  let value := (ProfileField.evaluate c rs).eval input
  let time := (ProfileTime.evaluate c rs).eval input
  change value.append time = _
  rw [one value, one time]
  have hv : value.get .here = vectorTensor (F t y) := by
    funext u
    rw [← coord u]
    exact agree (fun _ => 0) t y (u 0)
  have ht : time.get .here = vectorTensor (timeDeriv F t y) := by
    funext u
    rw [← coord u]
    exact ProfileTime.evaluate_eq_timeDeriv c rs w agree (fun _ => 0) t y (u 0)
  rw [hv, ht]
  rfl

private theorem move_zero (c : Chart) (rs : List Member) (w : Tensor (ProfileField.Data c rs)) :
    movedShapeParams c rs w (fun _ => 0) = shapeParams c rs w := by
  simp [movedShapeParams, movedParams, phaseRate, shapeParams]

attribute [local irreducible] ProfileField.evaluate ProfileTime.evaluate TensorMap.eval

private theorem profile_from_velocity (s : Layout n) (m : ℕ) (w : (candidate s m).witness) :
    let l := shiftLayout s
    profile s (baseData s m w.val) = decodeAffine l.chart l.centre l.tangents l.arity (velocityWitness s m w).val := by
  intro l
  rw [profile_eq, velocityWitness_data s m w]
  rfl

private theorem centre_is_profile (c : Chart) (f : FieldSpec) (fs : List FieldSpec)
    (arity : fs.length = c.parameters) (a : Tensor (FamilyData c f fs)) :
    let p := centreData c f fs a
    shapeInfoField (shapeParams (f.chart c) f.members p) (givenJets (f.chart c) f.members p).model =
      DefectFields.centreProfile (decodeAffine c f fs arity a) := by
  intro p
  rfl

private theorem tangent_is_profile (c : Chart) (f : FieldSpec) (fs : List FieldSpec)
    (arity : fs.length = c.parameters) (a : Tensor (FamilyData c f fs)) (i : Fin c.parameters) :
    let g := fs.get (i.cast arity.symm)
    let b := tangentData c f fs a (i.cast arity.symm)
    let p := centreData c f fs a
    shapeInfoField (withOrigin (shapeParams (f.chart c) f.members p) (shapeParams (g.chart c) g.members b).origin)
      (givenJets (g.chart c) g.members b).model = DefectFields.tangentProfile (decodeAffine c f fs arity a) i := rfl

set_option maxHeartbeats 750000 in
/-- Values and time derivatives of the fixed-phase centre agree with the
paper centre coefficient field on every Cartesian query. -/
theorem centreVelocityJet_eq (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (agree : ∀ (c : Chart) (rs : List Member) (v : (ProfileField.certificate c rs).witness),
      AgreesWithPaper c rs v.val)
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    let R := profile s (baseData s m w.val)
    (centreVelocityJet s).eval (fieldInput s (baseData s m w.val) q t y) =
      .cons (vectorTensor (DefectFields.centreProfile R t y))
        (.cons (vectorTensor (timeDeriv (DefectFields.centreProfile R) t y)) .nil) := by
  intro R
  let l := shiftLayout s
  let family := velocityWitness s m w
  let centre := centreWitness l.chart l.centre l.tangents l.arity family
  have eq := fieldJet_at_zero _ _ centre (agree _ _ centre) t y
  have model := velocityPart_eval s (baseData s m w.val) l.centre (header l.chart) q t y
  dsimp only at eq
  dsimp only at model
  rw [← velocityWitness_data s m w] at model
  have data_eq : centre.val = centreData l.chart l.centre l.tangents family.val := rfl
  erw [data_eq, move_zero, centre_is_profile l.chart l.centre l.tangents l.arity family.val] at eq
  dsimp only [R]
  rw [profile_from_velocity]
  exact model.trans eq

set_option maxHeartbeats 750000 in
/-- Values and time derivatives of a fixed-phase tangent use its own origin
and the same phase as the paper tangent coefficient field. -/
theorem tangentVelocityJet_eq (s : Layout n) (m : ℕ) (w : (candidate s m).witness) (i : Fin (count s))
    (agree : ∀ (c : Chart) (rs : List Member) (v : (ProfileField.certificate c rs).witness),
      AgreesWithPaper c rs v.val)
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    let R := profile s (baseData s m w.val)
    (tangentVelocityJet s i).eval (fieldInput s (baseData s m w.val) q t y) =
      .cons (vectorTensor (DefectFields.tangentProfile R i t y))
        (.cons (vectorTensor (timeDeriv (DefectFields.tangentProfile R i) t y)) .nil) := by
  intro R
  let l := shiftLayout s
  let j := i.cast l.arity.symm
  let family := velocityWitness s m w
  let f := l.tangents.get j
  let tangent := tangentWitness l.chart l.centre l.tangents l.arity family j
  have eq := fieldJet_at_zero _ _ tangent (agree _ _ tangent) t y
  have phase := tangent_movedShape_eq l.chart l.centre l.tangents family.val (fun _ => 0) j
  change movedShapeParams (f.chart l.chart) f.members tangent.val (fun _ => 0) = _ at phase
  dsimp only at eq phase
  have data_eq : tangent.val = tangentData l.chart l.centre l.tangents family.val j := rfl
  erw [phase, data_eq, move_zero, tangent_is_profile l.chart l.centre l.tangents l.arity family.val i] at eq
  have model := velocityPart_eval s (baseData s m w.val) f (tangentOffset l.chart l.centre l.tangents j.val) q t y
  dsimp only at model
  rw [← velocityWitness_data s m w] at model
  dsimp only [R]
  rw [profile_from_velocity]
  exact model.trans eq

set_option maxHeartbeats 750000 in
/-- The moving velocity and time derivative share the paper affine weights
and parameter-dependent radial phase. -/
theorem velocityTimeJet_eq (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (agree : ∀ (c : Chart) (rs : List Member) (v : (ProfileField.certificate c rs).witness),
      AgreesWithPaper c rs v.val)
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    let R := profile s (baseData s m w.val)
    (velocityTimeJet s).eval (fieldInput s (baseData s m w.val) q t y) =
      .cons (vectorTensor (R.field q t y)) (.cons (vectorTensor (timeDeriv (R.field q) t y)) .nil) := by
  intro R
  let l := shiftLayout s
  let a := velocityWitness s m w
  let z : Tensor (Vec (count s)) := fun u => q (u 0)
  let input : Tuple Tensor (Family s :: Query s) :=
    .cons a.val (.cons z (.cons (scalar t) (.cons (vectorTensor y) .nil)))
  have shape : R = decodeAffine l.chart l.centre l.tangents l.arity a.val := by
    exact profile_from_velocity s m w
  have centre := agree _ _ (centreWitness l.chart l.centre l.tangents l.arity a)
  have tangent (j : Fin l.tangents.length) := agree _ _ (tangentWitness l.chart l.centre l.tangents l.arity a j)
  let value := (ProfileField.affine l.chart l.centre l.tangents l.arity).eval input
  let time := (ProfileTime.affine l.chart l.centre l.tangents l.arity).eval input
  have eta (u : Coord [3]) : vecCoord (u 0) = u := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
  have hv : value.get .here = vectorTensor (R.field q t y) := by
    rw [shape]
    funext u
    rw [← eta u]
    exact decodeAffine_field_eval l.chart l.centre l.tangents l.arity a.val centre tangent q t y (u 0)
  have ht : time.get .here = vectorTensor (timeDeriv (R.field q) t y) := by
    rw [shape]
    funext u
    rw [← eta u]
    exact ProfileTime.affine_eq_timeDeriv l.chart l.centre l.tangents l.arity a centre tangent q t y (u 0)
  unfold velocityTimeJet
  erw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, velocityInputs_eval, ← velocityWitness_data s m w]
  change value.append time = _
  rw [one value, one time, hv, ht]
  rfl

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
