import Certificate.ReferenceInstantiation
import Translation.GivenCandidateData
import Translation.InstantiationCandidateData

namespace AlpogeBuckmaster.Translation.ReferenceInstantiation
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open InstantiationCandidate (Layout)
open private pull from Certificate.AppendBlock
open private baseArgs_eval blockArgs_eval pull_mem from Translation.AppendBlock
open private shiftInput_eval from Translation.CellConstants
noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (InstantiationCandidate.Data s) :=
  AppendBlock.baseData (scaledWidth s) w

def scaledData (s : Layout n) (w : Tensor (Data s)) : Tensor (ScaledReference.Data (chart s) (members s)) :=
  AppendBlock.blockData (width s) w

def referenceData (s : Layout n) (w : Tensor (Data s)) : Tensor (ProfileField.Data (chart s) (members s)) :=
  ShiftEnclosure.referenceData (rowLayout s).rowShift.shift (InstantiationCandidate.shiftTable s (baseData s w))

def cellData (s : Layout n) (w : Tensor (Data s)) : Tensor (ShapeCandidate.Data (rowLayout s)) :=
  AdjointCandidate.baseData s.base (InstantiationCandidate.baseData s (baseData s w))

def shape (s : Layout n) (w : Tensor (Data s)) : GivenShapeEntry s.base.base.rowShift.shift.chart.parameters :=
  GivenCandidate.shape (rowLayout s) (cellData s w)

def instanceData (s : Layout n) (w : Tensor (Data s))
    (X : Instance.InstanceData s.base.base.rowShift.shift.chart.parameters C nE nM) :
    Instance.InstanceData s.base.base.rowShift.shift.chart.parameters C nE nM :=
  GivenCandidate.instanceData (rowLayout s) (cellData s w) X

private theorem referenceInput_eval (s : Layout n) (w : Tensor (Data s)) :
    (referenceInput s).eval (.cons w .nil) = .cons (referenceData s w) .nil := by
  let v := baseData s w
  let a := InstantiationCandidate.baseData s v
  let u := cellData s w
  have hf : (baseInput s).eval (.cons w .nil) = .cons v .nil := rfl
  have pressure : (AppendBlock.prefixMap (InstantiationCandidate.width s) (InstantiationCandidate.pressureWidth s)).eval
      (.cons v .nil) = .cons a .nil := rfl
  have adjoint : (AdjointCandidate.baseInput s.base).eval (.cons a .nil) = .cons u .nil := rfl
  rw [referenceInput]
  erw [TensorMap.pipeMaps_eval, hf, TensorMap.pipeMaps_eval, pressure, TensorMap.pipeMaps_eval, adjoint,
    TensorMap.pipeMaps_eval, shiftInput_eval]
  rfl

attribute [local irreducible] referenceInput

private theorem referenceArgs_eval (s : Layout n) (w : Tensor (Data s)) (ε : Tensor R0)
    (xs : Tuple Tensor (Tests s).tail) :
    (referenceArgs s).eval (.cons w (.cons ε xs)) =
      .cons (referenceData s w) (.cons (scaledData s w) (.cons ε .nil)) := by
  rw [referenceArgs]
  erw [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, blockArgs_eval]
  change ((referenceInput s).eval (.cons w .nil)).append (.cons (scaledData s w) (.cons ε .nil)) = _
  rw [referenceInput_eval]
  rfl

attribute [local irreducible] Region.Mem ScaledReference.region

/-- Retain the full instantiation certificate on the shared prefix. -/
def baseWitness (s : Layout n) (w : (certificate s).witness) : (InstantiationCandidate.certificate s).witness := by
  refine ⟨baseData s w.val, fun xs hp => ?_⟩
  have args := baseArgs_eval (a := width s) (b := scaledWidth s) w.val xs
  have pre : (certificate s).premise.Mem w.val xs := (pull_mem _ _ _ _ _ _ args).mpr hp
  have pass := w.property xs pre
  simp only [certificate, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ args).mp pass.1

def cellWitness (s : Layout n) (w : (certificate s).witness) :
    (CellConstants.certificate (rowLayout s)).witness :=
  AdjointCandidate.constantsWitness s.base (InstantiationCandidate.baseWitness s (baseWitness s w))

set_option maxHeartbeats 800000 in
/-- Every positive slack checks the scaled suffix against the ordinary
reference from the shared shift table. -/
theorem scaled_pass (s : Layout n) (w : (certificate s).witness) (ε : ℝ) (he : 0 < ε) :
    (ScaledReference.region (chart s) (members s)).Mem (referenceData s w.val)
      (.cons (scaledData s w.val) (.cons (fun _ => ε) .nil)) := by
  let tail : Tuple Tensor (Tests s).tail :=
    .cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))))
  let xs : Tuple Tensor (Tests s) := .cons (fun _ => ε) tail
  let v := baseData s w.val
  have hp : (AdjointCandidate.certificate s.base).premise.Mem (InstantiationCandidate.baseData s v) xs := by
    unfold AdjointCandidate.certificate Region.Mem
    change (∀ _ : Coord [], 0 < ε) ∧ True
    exact ⟨fun _ => he,trivial⟩
  have hb : (InstantiationCandidate.certificate s).premise.Mem v xs :=
    (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := InstantiationCandidate.width s)
      (b := InstantiationCandidate.pressureWidth s) v xs)).mpr hp
  have h : (certificate s).premise.Mem w.val xs :=
    (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := width s) (b := scaledWidth s) w.val xs)).mpr hb
  have pass := w.property xs h
  simp only [certificate, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ (referenceArgs_eval s w.val (fun _ => ε) tail)).mp pass.2

/-- Install the reference Hessian from the ordinary field, then decode the
pressure and adjoints alongside the existing cell data. -/
def dataWithPressure (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (pr : PressureShapeEntry s.base.base.rowShift.shift.chart.parameters) :
    CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM :=
  let f := shape s w
  InstantiationCandidate.dataWithPressure s (baseData s w) reps
    {D with givenHess := knotZeroHess f.params f.model} count f pr

set_option maxHeartbeats 800000 in
/-- The reference shape condition survives the pressure and adjoint installs
because they affect distinct fields of the same ambient cell data. -/
theorem given_shape_of_scaled
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData s.base.base.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers)
    (pr : PressureShapeEntry s.base.base.rowShift.shift.chart.parameters) (S : ScaledJetData)
    (valid : IsScaledJetData S) (same : (shape s w.val).model = S.toJets.model) :
    IsScaledJetEntry (dataWithPressure s w.val reps D count pr) (instanceData s w.val X) (shape s w.val) S := by
  let v := baseData s w.val
  let a := InstantiationCandidate.baseData s v
  let A := AdjointShape.withAdjointData (AdjointCandidate.adjointLayout s.base)
    (AdjointCandidate.adjointData s.base a) (InstantiationCandidate.withPressure D (InstantiationCandidate.profile s v) pr)
  let cell : (CellConstants.certificate (rowLayout s)).witness := ⟨cellData s w.val,(cellWitness s w).property⟩
  have h := GivenCandidate.of_cell_witness regularity agree (rowLayout s) cell reps A count X N S valid same
  exact h.1

end
end AlpogeBuckmaster.Translation.ReferenceInstantiation
