import Auxiliary.AffineEvaluation
import Translation.DecodedProfile
import Translation.RowShift
import Translation.ShiftNumbers

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ShiftEnclosure
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
noncomputable section

/-- Correspondence between one certified DSL field and the paper's field on
its decoded orbit closure, with the same moved phase. -/
def AgreesWithPaper (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) : Prop :=
  ∀ (q : Fin c.parameters → ℝ) (σ : ℝ) (y : Space3) (i : Fin 3),
    let v : Tensor (Vec c.parameters) := fun u => q (u 0)
    ((evaluate c rs).eval (.cons w (.cons v (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))).get
        .here (vecCoord i) =
      shapeInfoField (movedShapeParams c rs w v) (givenJets c rs w).model σ y i

set_option maxHeartbeats 600000 in
/-- The decoded paper field is the affine evaluator once each constituent field
agrees with its decoded orbit closure. Both use the same q in the phase and the sum. -/
theorem decodeAffine_field_eval (c : Chart) (f : FieldSpec) (fs : List FieldSpec)
    (arity : fs.length = c.parameters) (w : Tensor (FamilyData c f fs))
    (centre : AgreesWithPaper (f.chart c) f.members (centreData c f fs w))
    (tangent : ∀ j : Fin fs.length,
      AgreesWithPaper ((fs.get j).chart c) (fs.get j).members (tangentData c f fs w j))
    (q : Fin c.parameters → ℝ) (σ : ℝ) (y : Space3) (i : Fin 3) :
    let v : Tensor (Vec c.parameters) := fun u => q (u 0)
    ((affine c f fs arity).eval (.cons w (.cons v (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))).get
        .here (vecCoord i) = (decodeAffine c f fs arity w).field q σ y i := by
  intro v
  let P := decodeAffine c f fs arity w
  let origin (j : Fin fs.length) :=
    (shapeParams ((fs.get j).chart c) (fs.get j).members (tangentData c f fs w j)).origin
  let jets (j : Fin fs.length) :=
    (givenJets ((fs.get j).chart c) (fs.get j).members (tangentData c f fs w j)).model
  have base : movedShapeParams (f.chart c) f.members (centreData c f fs w) v = P.paramsAt q := rfl
  have centreOrigin : withOrigin (P.paramsAt q) P.centreOrigin = P.paramsAt q := rfl
  have tangentOrigin (j : Fin fs.length) : movedShapeParams ((fs.get j).chart c) (fs.get j).members
      (tangentData c f fs w j) v = withOrigin (P.paramsAt q) (P.tangentOrigin (j.cast arity)) := by
    refine (tangent_movedShape_eq c f fs w v j).trans ?_
    rw [base]
    have index : (j.cast arity).cast arity.symm = j := Fin.ext rfl
    exact congrArg (fun j => withOrigin (P.paramsAt q) (origin j)) index.symm
  refine (affine_eval c f fs arity w v (fun _ => σ) (vectorTensor y) i).trans ?_
  change _ = ((shapeInfoField (withOrigin (P.paramsAt q) P.centreOrigin) P.centre σ y) +
    ∑ j, q j • shapeInfoField (withOrigin (P.paramsAt q) (P.tangentOrigin j)) (P.tangent j) σ y) i
  have sum_proj (g : Fin c.parameters → Space3) : (∑ j, g j) i = ∑ j, g j i :=
    map_sum (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i) _ _
  simp only [PiLp.add_apply, sum_proj, PiLp.smul_apply, smul_eq_mul, centreOrigin]
  have eqCentre := (centre q σ y i).trans
    (congrArg (fun B => shapeInfoField B P.centre σ y i) base)
  refine congrArg₂ (· + ·) eqCentre ?_
  let e : Fin fs.length ≃ Fin c.parameters := finCongr arity
  refine Eq.trans ?_ (e.sum_comp (fun j =>
    q j * shapeInfoField (withOrigin (P.paramsAt q) (P.tangentOrigin j)) (P.tangent j) σ y i))
  apply Finset.sum_congr rfl
  intro j _
  refine congrArg₂ (· * ·) rfl ((tangent j q σ y i).trans ?_)
  refine (congrArg (fun p => shapeInfoField p (jets j) σ y i) (tangentOrigin j)).trans ?_
  have index : (e j).cast arity.symm = j := Fin.ext rfl
  exact congrArg (fun k => shapeInfoField (withOrigin (P.paramsAt q) (P.tangentOrigin (e j))) (jets k) σ y i)
    index.symm

end
end AlpogeBuckmaster.Translation.ProfileField

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem ProfileField
noncomputable section

/-- The shift field uses the same family block as its canonical profile entry. -/
theorem decodeProfile_field_eq (s : Layout) (w : Tensor (Data s))
    (centre : AgreesWithPaper (s.centre.chart s.chart) s.centre.members
      (centreData s.chart s.centre s.tangents (familyData s w)))
    (tangent : ∀ j : Fin s.tangents.length,
      AgreesWithPaper ((s.tangents.get j).chart s.chart) (s.tangents.get j).members
        (tangentData s.chart s.centre s.tangents (familyData s w) j))
    (q : Fin s.chart.parameters → ℝ) : (decodeProfile s w).field q = familyAt s w q := by
  funext σ y
  ext i
  have eq := decodeAffine_field_eval s.chart s.centre s.tangents s.arity (familyData s w) centre tangent q σ y i
  let sample : TensorMap [Data s, Vec s.chart.parameters, R0, Vec 3]
      [FamilyData s.chart s.centre s.tangents, Vec s.chart.parameters, R0, Vec 3] :=
    tensorMap [w,q,σ,y] =>
      letTensor block : FamilyData s.chart s.centre s.tangents := slice w scalarWidth;
      yieldTensors [block,q,σ,y]
  change _ = ((TensorMap.pipeMaps sample (affine s.chart s.centre s.tangents s.arity)).eval
    (.cons w (.cons (fun u => q (u 0)) (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))).get
      .here (vecCoord i)
  rw [TensorMap.pipeMaps_eval]
  exact eq.symm

/-- All shift clauses hold for the canonical profile entry as soon as the
certificate's centre and tangent evaluators have been identified on the decoded orbits. -/
theorem shiftNumbersBounded_decodedProfile (s : Layout) (w : (certificate s).witness)
    (D : CellLayerData s.chart.parameters C nE nM)
    (centre : AgreesWithPaper (s.centre.chart s.chart) s.centre.members
      (centreData s.chart s.centre s.tangents (familyData s w.val)))
    (tangent : ∀ j : Fin s.tangents.length,
      AgreesWithPaper ((s.tangents.get j).chart s.chart) (s.tangents.get j).members
        (tangentData s.chart s.centre s.tangents (familyData s w.val) j)) :
    ShiftNumbersBounded (withShiftData s w.val D) (decodeProfile s w.val) (decodeShift s w.val) :=
  shiftNumbersBounded_of_profile s w D (decodeProfile s w.val)
    (fun q _ => decodeProfile_field_eq s w.val centre tangent q)

end
end AlpogeBuckmaster.Translation.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.RowShift
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open Breakdown.CellLayerSystem ProfileField ShiftEnclosure
noncomputable section

/-- The row predicate and the shift bounds use one packed witness and its
shared scalar table. The analytic input concerns the constituent field evaluators. -/
theorem rowValues_shiftNumbersBounded (s : RowShift.Layout n) (w : (RowShift.certificate s).witness)
    (D : CellLayerData s.shift.chart.parameters C nE nM)
    (agree : ∀ (c : Chart) (rs : List Member) (v : (ProfileField.certificate c rs).witness),
      AgreesWithPaper c rs v.val) :
    let v := shiftData s w.val
    Instance.IsRowValues
      (CellMesh.decodeMesh s.rows.mesh (RowFamily.meshData s.rows (rowData s w.val)))
      (RowFamily.decodeRows s.rows (rowData s w.val)) s.rows.azimuthOrder
      (packedEntry v 0 ScalarField.rowWeightMax.column) ∧
    ShiftNumbersBounded (withShiftData s.shift v D) (decodeProfile s.shift v) (decodeShift s.shift v) := by
  let family := familyWitness s.shift (shiftWitness s w)
  exact ⟨isRowValues_of_witness s w,
    shiftNumbersBounded_decodedProfile s.shift (shiftWitness s w) D
      (agree _ _ (centreWitness _ _ _ s.shift.arity family))
      (fun j => agree _ _ (tangentWitness _ _ _ s.shift.arity family j))⟩

end
end AlpogeBuckmaster.Translation.RowShift
