import Translation.ProfileJacobianMembers
import Translation.DecodedProfileEval
import Translation.AdjointDefectTime
import Translation.AdjointDefectPotential

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode DefectFields Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation ProfileField FourierReference MeasureTheory
open ShiftEnclosure (vectorTensor)
open private adjointTimeArgs_eval from Translation.AdjointDefectTime
open private shared_shape from Auxiliary.AdjointEnclosureField
open private to_vector_tuple from Translation.AdjointDefectPotential
noncomputable section
set_option maxHeartbeats 1000000

private def centrePoint (c : Chart) (f : FieldSpec) (fs : List FieldSpec) :
    TensorMap [FamilyData c f fs,Vec c.parameters,R0,Vec 3]
      [Data (f.chart c) f.members,Vec c.parameters,R0,Vec 3] :=
  tensorMap [w,q,σ,y] =>
    letTensor centre : Data (f.chart c) f.members := extract c f (header c) w;
    yieldTensors [centre,q,σ,y]

def movedCentreValue (c : Chart) (f : FieldSpec) (fs : List FieldSpec) :
    TensorMap [FamilyData c f fs,Vec c.parameters,R0,Vec 3] [V3] :=
  (centrePoint c f fs).pipeMaps (ProfileField.evaluate (f.chart c) f.members)

def movedCentreJacobian (c : Chart) (f : FieldSpec) (fs : List FieldSpec) :
    TensorMap [FamilyData c f fs,Vec c.parameters,R0,Vec 3] [J3] :=
  (centrePoint c f fs).pipeMaps (givenJacobianMap (f.chart c) f.members)

theorem movedCentreValue_eval (c : Chart) (f : FieldSpec) (fs : List FieldSpec)
    (arity : fs.length = c.parameters) (v : Tensor (FamilyData c f fs))
    (agree : AgreesWithPaper (f.chart c) f.members (centreData c f fs v))
    (q : Fin c.parameters → ℝ) (σ : ℝ) (y : Space) :
    (movedCentreValue c f fs).eval (sampleArgs v q σ y) =
      .cons (vectorTensor (profileCentreAt (decodeAffine c f fs arity v) q σ y)) .nil := by
  apply to_vector_tuple
  intro i
  erw [movedCentreValue, TensorMap.pipeMaps_eval]
  exact agree q σ y i

theorem movedCentreJacobian_ae (c : Chart) (f : FieldSpec) (fs : List FieldSpec)
    (arity : fs.length = c.parameters) (v : (affineCertificate c f fs arity).witness) (q : Fin c.parameters → ℝ)
    (conj : ConjugateKeys (withOrigin ((decodeAffine c f fs arity v.val).paramsAt q)
      (decodeAffine c f fs arity v.val).centreOrigin) (decodeAffine c f fs arity v.val).centre)
    (flip : FlipKeys (withOrigin ((decodeAffine c f fs arity v.val).paramsAt q)
      (decodeAffine c f fs arity v.val).centreOrigin) (decodeAffine c f fs arity v.val).centre) :
    let W := profileCentreAt (decodeAffine c f fs arity v.val) q
    ∀ᵐ y : Space ∂volume, ∀ σ : ℝ,
      (movedCentreJacobian c f fs).eval (sampleArgs v.val q σ y) =
        .cons (matrixTensor (fderiv ℝ (W σ) y)) .nil := by
  intro W
  let w := centreWitness c f fs arity v
  let Q : Tensor (Vec c.parameters) := fun i => q (i 0)
  have eq := givenJacobianMap_ae_tensor (f.chart c) f.members w Q conj flip
  filter_upwards [eq] with y hy σ
  erw [movedCentreJacobian, TensorMap.pipeMaps_eval]
  exact hy σ

def adjointValue (s : AdjointShape.Layout k) (j : Fin k) :
    TensorMap [AdjointShape.Data s,Vec k,R0,Vec 3] [V3] :=
  (adjointTimeArgs s j).pipeMaps (ProfileField.evaluate s.chart (s.members j))

def adjointJacobian (s : AdjointShape.Layout k) (j : Fin k) :
    TensorMap [AdjointShape.Data s,Vec k,R0,Vec 3] [J3] :=
  (adjointTimeArgs s j).pipeMaps (givenJacobianMap s.chart (s.members j))

theorem adjointValue_eval (s : AdjointShape.Layout k) (v : Tensor (AdjointShape.Data s)) (j : Fin k)
    (agree : AgreesWithPaper s.chart (s.members j) (AdjointShape.fieldData s v j))
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) :
    (adjointValue s j).eval (sampleArgs v q σ y) = .cons (vectorTensor
      (shapeInfoField (AdjointShape.decode s v).params ((AdjointShape.decode s v).field j) σ y)) .nil := by
  apply to_vector_tuple
  intro i
  simp only [adjointValue, TensorMap.pipeMaps_eval, adjointTimeArgs_eval]
  exact AdjointEnclosure.adjoint_evaluate s v j agree σ y i

theorem adjointJacobian_ae (s : AdjointShape.Layout k) (w : (AdjointShape.certificate s).witness)
    (j : Fin k) (hj : j ∈ AdjointShape.activeSet s)
    (conj : ConjugateKeys (AdjointShape.decode s w.val).params ((AdjointShape.decode s w.val).field j))
    (flip : FlipKeys (AdjointShape.decode s w.val).params ((AdjointShape.decode s w.val).field j)) :
    let Z := shapeInfoField (AdjointShape.decode s w.val).params ((AdjointShape.decode s w.val).field j)
    ∀ᵐ y : Space ∂volume, ∀ (q : Fin k → ℝ) (σ : ℝ),
      (adjointJacobian s j).eval (sampleArgs w.val q σ y) =
        .cons (matrixTensor (fderiv ℝ (Z σ) y)) .nil := by
  intro Z
  let v := AdjointShape.fieldWitness s w j hj
  have motion : movedShapeParams s.chart (s.members j) v.val (fun _ => 0) =
      shapeParams s.chart (s.members j) v.val := by
    simp [movedShapeParams,movedParams,phaseRate,shapeParams]
  have eq := motion.trans (shared_shape s w.val j)
  have jac := givenJacobianMap_ae_tensor s.chart (s.members j) v (fun _ => 0) (eq.symm ▸ conj) (eq.symm ▸ flip)
  dsimp only at jac
  rw [eq] at jac
  filter_upwards [jac] with y hy q σ
  simp only [adjointJacobian, TensorMap.pipeMaps_eval, adjointTimeArgs_eval]
  exact hy σ

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
