import Translation.ReductionActuatorPairing
import Auxiliary.AdjointEnclosureField
import Auxiliary.OffsetEnclosureCandidate
import Translation.AdjointDefectDensity

namespace AlpogeBuckmaster.Translation.ReductionActuatorPairing
open NumericalCertificates RealNode Breakdown
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open OffsetEnclosure (scalar)
open ShiftEnclosure (vectorTensor)
open private one from Translation.AppendBlock
open private dataMap from Certificate.AppendBlock
open private adjointFieldInput fieldPoint from Certificate.ReductionActuatorPairing
open private dataMap_eval from Auxiliary.OffsetEnclosureCandidate

noncomputable section

def supportData (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) :
    Tensor (RowActuators.Data (rows s)) :=
  ((supportInput s).eval (.cons w .nil)).get .here

abbrev actuatorLayout (s : ReductionAdjoint.Layout n) := RowActuators.supportLayout (rows s)
abbrev actuatorMembers (s : ReductionAdjoint.Layout n) (i : Fin (count s)) :=
  ((actuatorLayout s).members i).map ProfileField.CompactMember.rep

def actuatorData (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (i : Fin (count s)) : Tensor (ProfileField.Data ((actuatorLayout s).chart i) (actuatorMembers s i)) :=
  (((actuatorLayout s).field i).eval (.cons (supportData s w) .nil)).get .here

def adjointPrefix (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) :
    Tensor (AdjointCandidate.Data (ReductionAdjoint.enclosure s).base) :=
  ((adjointInput s).eval (.cons w .nil)).get .here

abbrev adjointTable (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) :=
  AdjointCandidate.adjointData (ReductionAdjoint.enclosure s).base (adjointPrefix s w)

abbrev adjointLayout (s : ReductionAdjoint.Layout n) := AdjointEnclosure.adjoints (ReductionAdjoint.enclosure s)

def decodedActuator (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (i : Fin (count s)) : ℝ → Space → Space :=
  let c := (actuatorLayout s).chart i
  let rs := actuatorMembers s i
  let v := actuatorData s w i
  shapeInfoField (ProfileField.shapeParams c rs v) (ProfileField.givenJets c rs v).model

def decodedAdjoint (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (j : Fin (count s)) : ℝ → Space → Space :=
  let a := AdjointShape.decode (adjointLayout s) (adjointTable s w)
  shapeInfoField a.params (a.field j)

def ActuatorAgreement (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (i : Fin (count s)) : Prop :=
  ProfileField.AgreesWithPaper ((actuatorLayout s).chart i) (actuatorMembers s i) (actuatorData s w i)

def AdjointAgreement (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (j : Fin (count s)) : Prop :=
  let a := adjointLayout s
  ProfileField.AgreesWithPaper a.chart (a.members j) (AdjointShape.fieldData a (adjointTable s w) j)

private theorem coord_eta (u : Coord [3]) : vecCoord (u 0) = u := by
  funext k
  exact Fin.cases rfl (fun j => Fin.elim0 j) k

private def fieldQuery
    (w : Tensor P) (k : ℕ) (t : ℝ) (y : Space) : Tuple Tensor [P,Vec k,R0,Vec 3] :=
  .cons w (.cons (fun _ => 0) (.cons (scalar t) (.cons (vectorTensor y) .nil)))

attribute [local irreducible] ProfileField.evaluate

private theorem evaluate_of_coords {P : TensorTy} {k : ℕ}
    (f : TensorMap [P,Vec k,R0,Vec 3] [Vec 3]) (v : Tensor P) (t : ℝ) (y result : Space)
    (coordinates : ∀ l, (f.eval (fieldQuery v k t y)).get .here (vecCoord l) = result l) :
    f.eval (fieldQuery v k t y) = .cons (vectorTensor result) .nil := by
  refine (one _).trans (congrArg (fun z => Tuple.cons z .nil) ?_)
  funext u
  rw [← coord_eta u]
  exact coordinates (u 0)

private theorem measured_of_eval {P : TensorTy} {k : ℕ}
    (f : TensorMap [P,Vec k,R0,Vec 3] [Vec 3]) (v : Tensor P) (F : ℝ → Space → Space)
    (eval : ∀ t y, f.eval (fieldQuery v k t y) = .cons (vectorTensor (F t y)) .nil) :
    Measurable (fun p : ℝ × Space => F p.1 p.2) := by
  let evalSpace : ℝ × Space → Space := fun p =>
    WithLp.toLp 2 (fun l : Fin 3 => (f.eval (fieldQuery v k p.1 p.2)).get .here (vecCoord l))
  have meas : Measurable evalSpace :=
    AdjointDefectEnclosure.vectorProgram_measurable f v 0
  have eq : evalSpace = fun p => F p.1 p.2 := by
    funext p
    unfold evalSpace
    rw [eval]
    rfl
  rwa [eq] at meas

private theorem actuator_evaluate (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (v : Tensor (ProfileField.Data c rs)) (agree : ProfileField.AgreesWithPaper c rs v)
    (t : ℝ) (y : Space) :
    (ProfileField.evaluate c rs).eval (fieldQuery v c.parameters t y) =
      .cons (vectorTensor (shapeInfoField (ProfileField.shapeParams c rs v) (ProfileField.givenJets c rs v).model t y)) .nil := by
  apply evaluate_of_coords
  intro l
  have h := agree (fun _ => 0) t y l
  have motion : ProfileField.movedShapeParams c rs v (fun _ => 0) = ProfileField.shapeParams c rs v := by
    simp [ProfileField.movedShapeParams, movedParams, phaseRate, ProfileField.shapeParams]
  exact h.trans (congrArg (fun p => shapeInfoField p (ProfileField.givenJets c rs v).model t y l) motion)

private theorem adjoint_evaluate (a : AdjointShape.Layout k) (v : Tensor (AdjointShape.Data a))
    (j : Fin k) (agree : ProfileField.AgreesWithPaper a.chart (a.members j) (AdjointShape.fieldData a v j))
    (t : ℝ) (y : Space) :
    (ProfileField.evaluate a.chart (a.members j)).eval
      (fieldQuery (AdjointShape.fieldData a v j) a.chart.parameters t y) =
      .cons (vectorTensor (shapeInfoField (AdjointShape.decode a v).params ((AdjointShape.decode a v).field j) t y)) .nil := by
  apply evaluate_of_coords
  exact AdjointEnclosure.adjoint_evaluate a v j agree t y

private theorem fieldPoint_eval (s : ReductionAdjoint.Layout n) (m k : ℕ)
    (w : Tensor (Data s m)) (ε t : ℝ) (y : Space) :
    (fieldPoint s m k).eval (sampled s m w ε t y) =
      .cons (fun _ => 0) (.cons (scalar t) (.cons (vectorTensor y) .nil)) := by
  change Tuple.cons (F := Tensor) (a := Vec k) (fun _ => ((0 : ℤ) : ℝ))
    (.cons (scalar t) (.cons (vectorTensor y) .nil)) = _
  simp only [Int.cast_zero]

private theorem fieldSample_eval (s : ReductionAdjoint.Layout n) (m k : ℕ) (w : Tensor (Data s m))
    (head : TensorMap [ReductionAdjoint.Data s] [P]) (f : TensorMap [P,Vec k,R0,Vec 3] [Vec 3])
    (ε t : ℝ) (y : Space) :
    (((dataMap head [Block s m,R0,R0,Vec 3]).pairMaps (fieldPoint s m k)).pipeMaps f).eval (sampled s m w ε t y) =
      f.eval (fieldQuery ((head.eval (.cons (baseData s m w) .nil)).get .here) k t y) := by
  let tail : Tuple Tensor [Block s m,R0,R0,Vec 3] :=
    .cons (packedBlock s m w) (.cons (scalar ε) (.cons (scalar t) (.cons (vectorTensor y) .nil)))
  have read : (dataMap head [Block s m,R0,R0,Vec 3]).eval (sampled s m w ε t y) =
      .cons ((head.eval (.cons (baseData s m w) .nil)).get .here) .nil :=
    (dataMap_eval head (baseData s m w) tail).trans (one (head.eval (.cons (baseData s m w) .nil)))
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, read, fieldPoint_eval]
  rfl

theorem actuator_eval (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m))
    (i : Fin (count s)) (ε t : ℝ) (y : Space) (agree : ActuatorAgreement s (baseData s m w) i) :
    (actuator s m i).eval (sampled s m w ε t y) =
      .cons (vectorTensor (decodedActuator s (baseData s m w) i t y)) .nil := by
  let r := actuatorLayout s
  let p := baseData s m w
  have read : (((supportInput s).pipeMaps (r.field i)).eval (.cons p .nil)).get .here =
      actuatorData s p i := by
    rw [TensorMap.pipeMaps_eval, one ((supportInput s).eval (.cons p .nil))]
    rfl
  rw [actuator, fieldSample_eval, read]
  exact actuator_evaluate _ _ _ agree t y

theorem adjoint_eval (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m))
    (j : Fin (count s)) (ε t : ℝ) (y : Space) (agree : AdjointAgreement s (baseData s m w) j) :
    (adjoint s m j).eval (sampled s m w ε t y) =
      .cons (vectorTensor (decodedAdjoint s (baseData s m w) j t y)) .nil := by
  let a := adjointLayout s
  let p := baseData s m w
  have read : (((adjointInput s).pipeMaps (adjointFieldInput s j)).eval (.cons p .nil)).get .here =
      AdjointShape.fieldData a (adjointTable s p) j := by
    rw [TensorMap.pipeMaps_eval, one ((adjointInput s).eval (.cons p .nil))]
    rfl
  rw [adjoint, fieldSample_eval, read]
  exact adjoint_evaluate _ _ j agree t y

theorem decodedActuator_measurable (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (i : Fin (count s)) (agree : ActuatorAgreement s w i) :
    Measurable (fun p : ℝ × Space => decodedActuator s w i p.1 p.2) :=
  measured_of_eval (ProfileField.evaluate ((actuatorLayout s).chart i) (actuatorMembers s i)) (actuatorData s w i)
    (decodedActuator s w i) (actuator_evaluate _ _ _ agree)

theorem decodedAdjoint_measurable (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (j : Fin (count s)) (agree : AdjointAgreement s w j) :
    Measurable (fun p : ℝ × Space => decodedAdjoint s w j p.1 p.2) :=
  measured_of_eval (ProfileField.evaluate (adjointLayout s).chart ((adjointLayout s).members j))
    (AdjointShape.fieldData (adjointLayout s) (adjointTable s w) j)
    (decodedAdjoint s w j) (adjoint_evaluate _ _ j agree)

end
end AlpogeBuckmaster.Translation.ReductionActuatorPairing
