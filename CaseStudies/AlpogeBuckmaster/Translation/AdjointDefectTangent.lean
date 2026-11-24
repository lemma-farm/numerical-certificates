import Translation.DecodedProfileEval
import Translation.AdjointDefectEnclosure

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation ProfileField
open ShiftEnclosure (vectorTensor)
open private tuple_one from Auxiliary.AdjointDefectEnclosure
noncomputable section

set_option maxHeartbeats 700000

private def movedTangentInputs (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (j : Fin fs.length) :
    TensorMap [FamilyData c f fs,Vec c.parameters,R0,Vec 3]
      [Data ((fs.get j).chart c) (fs.get j).members, Vec c.parameters,R0,Vec 3] :=
  let g := fs.get j
  tensorMap [w,q,σ,y] =>
    letTensor t : Data (g.chart c) g.members := extract c g (tangentOffset c f fs j.val) w;
    yieldTensors [t,q,σ,y]

/-- Evaluate one selected tangent with its own payload and the affine
family's shared moving phase. The query does not mix the tangent vectors. -/
def movedTangentValue (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (j : Fin fs.length) :
    TensorMap [FamilyData c f fs,Vec c.parameters,R0,Vec 3] [Vec 3] :=
  (movedTangentInputs c f fs j).pipeMaps (ProfileField.evaluate ((fs.get j).chart c) (fs.get j).members)

attribute [local irreducible] ProfileField.evaluate

private theorem movedTangent_shape (c : Chart) (f : FieldSpec) (fs : List FieldSpec)
    (arity : fs.length = c.parameters) (v : Tensor (FamilyData c f fs)) (j : Fin fs.length)
    (q : Fin c.parameters → ℝ) :
    let F := decodeAffine c f fs arity v
    let g := fs.get j
    let T := tangentData c f fs v j
    let Q : Tensor (Vec c.parameters) := fun u => q (u 0)
    let i : Fin c.parameters := j.cast arity
    movedShapeParams (g.chart c) g.members T Q = withOrigin (F.paramsAt q) (F.tangentOrigin i) ∧
      (givenJets (g.chart c) g.members T).model = F.tangent i := by
  intro F g T Q index
  have roundtrip : index.cast arity.symm = j := Fin.ext rfl
  have shape : movedShapeParams (g.chart c) g.members T Q =
      withOrigin (F.paramsAt q) (F.tangentOrigin index) := by
    rw [tangent_movedShape_eq c f fs v Q j]
    change withOrigin (F.paramsAt q) (shapeParams (g.chart c) g.members T).origin =
      withOrigin (F.paramsAt q) (F.tangentOrigin index)
    unfold F
    change _ = withOrigin _ ((shapeParams ((fs.get (index.cast arity.symm)).chart c)
      (fs.get (index.cast arity.symm)).members (tangentData c f fs v (index.cast arity.symm))).origin)
    rw [roundtrip]
  have jet : (givenJets (g.chart c) g.members T).model = F.tangent index := by
    unfold F
    change _ = (givenJets ((fs.get (index.cast arity.symm)).chart c) (fs.get (index.cast arity.symm)).members
      (tangentData c f fs v (index.cast arity.symm))).model
    rw [roundtrip]
  exact ⟨shape, jet⟩

theorem movedTangentValue_eval (c : Chart) (f : FieldSpec) (fs : List FieldSpec)
    (arity : fs.length = c.parameters) (v : Tensor (FamilyData c f fs)) (j : Fin fs.length)
    (agree : AgreesWithPaper ((fs.get j).chart c) (fs.get j).members (tangentData c f fs v j))
    (q : Fin c.parameters → ℝ) (σ : ℝ) (y : Space) :
    (movedTangentValue c f fs j).eval (sampleArgs v q σ y) = .cons
      (vectorTensor (profileTangentAt (decodeAffine c f fs arity v) q (j.cast arity) σ y)) .nil := by
  let F := decodeAffine c f fs arity v
  let g := fs.get j
  let T := tangentData c f fs v j
  let Q : Tensor (Vec c.parameters) := fun u => q (u 0)
  let body := (ProfileField.evaluate (g.chart c) g.members).eval
    (.cons T (.cons Q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))
  have hbody : (movedTangentValue c f fs j).eval (sampleArgs v q σ y) = body := by
    have input : (movedTangentInputs c f fs j).eval (sampleArgs v q σ y) =
        .cons T (.cons Q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))) := rfl
    calc
      _ = (ProfileField.evaluate (g.chart c) g.members).eval
          ((movedTangentInputs c f fs j).eval (sampleArgs v q σ y)) :=
        TensorMap.pipeMaps_eval _ _ _
      _ = body := congrArg _ input
  rw [hbody, tuple_one body]
  apply congrArg (fun a : Tensor (Vec 3) => Tuple.cons a .nil)
  funext u
  let i := u 0
  have eta : u = vecCoord i := by
    funext n
    exact Fin.cases rfl (fun m => Fin.elim0 m) n
  rw [eta]
  let index : Fin c.parameters := j.cast arity
  obtain ⟨shape, jet⟩ := movedTangent_shape c f fs arity v j q
  change movedShapeParams (g.chart c) g.members T Q = withOrigin (F.paramsAt q) (F.tangentOrigin index) at shape
  change (givenJets (g.chart c) g.members T).model = F.tangent index at jet
  have eq := agree q σ y i
  change body.get .here (vecCoord i) = profileTangentAt F q index σ y i
  change body.get .here (vecCoord i) = shapeInfoField (movedShapeParams (g.chart c) g.members T Q)
    (givenJets (g.chart c) g.members T).model σ y i at eq
  rw [eq, shape, jet]
  rfl

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
