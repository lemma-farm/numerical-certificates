import Certificate.InstanceDataReduction
import Translation.InstanceDataReductionView
import Translation.InstanceDataComplete
import Translation.InstanceDataLinkedPins
import Translation.ReductionAdjoint

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem
open WeightEnclosure
open private dataMap pull from Certificate.AppendBlock
open private baseArgs_eval pull_mem select_lift select_all one from Translation.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL
open private withQuad from Translation.ReductionAdjoint
noncomputable section

private theorem install_eq (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM)
    (pieces : D.pieces = fun q =>
      X.weights.pieces (X.epsFrame q) (X.muFrame q) X.epsSpeed X.muSpeed)
    (symmetries : D.cert.symmetries = modeSymmetries D.azimuthOrder) : install D X = D := by
  unfold install
  rw [← pieces]
  change {D with cert := {D.cert with symmetries := modeSymmetries D.azimuthOrder}} = D
  rw [← symmetries]


abbrev parameters (s : Layout n width c nE nM) := ReductionAdjoint.parameters s.base
abbrev modelLayout (s : Layout n width c nE nM) := ReductionView.modelLayout s.base s.model
abbrev root (s : Layout n width c nE nM) (w : Tensor (Data s)) :=
  ReductionView.reductionData s.base s.model w
abbrev modelView (s : Layout n width c nE nM) (w : Tensor (Data s)) :=
  ReductionView.modelLinkData s.base s.model w
abbrev instanceView (s : Layout n width c nE nM) (w : Tensor (Data s)) :=
  ModelLink.instanceData (modelLayout s) (modelView s w)
abbrev weightData (s : Layout n width c nE nM) (w : Tensor (Data s)) :=
  coupledWeights (rowLayout s) (instanceView s w)
abbrev polynomialData (s : Layout n width c nE nM) (w : Tensor (Data s)) :=
  ModelCandidate.modelData (modelLayout s) (ModelLink.modelData (modelLayout s) (modelView s w))
abbrev potentialData (s : Layout n width c nE nM) (w : Tensor (Data s)) :=
  FrozenEnclosureCandidate.potentialData s.base.base (ReductionAdjoint.baseData s.base (root s w))

def paperInstance (s : Layout n width c nE nM) (w : Tensor (Data s)) :
    Instance.InstanceData (parameters s) (Fin c) nE nM :=
  coupledInstance (rowLayout s) s.weights s.actuatorRange (instanceView s w)

def instanceData (s : Layout n width c nE nM) (w : Tensor (Data s)) :=
  ReductionAdjoint.instanceData s.base (root s w) (paperInstance s w)

/-- Supply the weights and polynomials before invoking the original
reduction decoder. That decoder still installs its own checked potential
pins before forming the profile target. -/
def ambient (s : Layout n width c nE nM) (w : Tensor (Data s))
    (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n) :
    CellLayerData (parameters s) (Fin c) nE nM :=
  let x := paperInstance s w
  let d := withWeightBounds s.weights.weights s.weights.bounds (weightData s w) D x.epsFrame x.muFrame
  InstanceModel.withModel s.model (polynomialData s w) (withSymmetries {d with azimuthOrder := 19}) count

def decodedData (s : Layout n width c nE nM) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :=
  ReductionAdjoint.decodedData s.base (root s w) reps (ambient s w D count) count B

private theorem replay_eval (f : TensorMap [P] [Q]) (w : Tensor P) (xs : Tuple Tensor T) :
    ((dataMap f T).pairMaps (.ret (liftRefs _ (inputRefs T)))).eval (.cons w xs) =
      .cons ((f.eval (.cons w .nil)).get .here) xs := by
  simp only [dataMap,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  change (f.eval (.cons w .nil)).append
    (selectTensors (.cons w xs) (liftRefs _ (inputRefs T))) = _
  rw [select_lift,select_all,one (f.eval _)]
  rfl

private theorem rootArgs_eval (s : Layout n width c nE nM) (w : Tensor (Data s)) (xs : Tuple Tensor (Tests s)) :
    (rootArgs s).eval (.cons w xs) = .cons (root s w) xs :=
  replay_eval _ w xs

private theorem modelArgs_eval (s : Layout n width c nE nM) (w : Tensor (Data s)) (xs : Tuple Tensor (Tests s)) :
    (ReductionView.modelLinkArgs s.base s.model width).eval (.cons w xs) = .cons (modelView s w) xs :=
  ReductionView.modelLinkArgs_eval s.base s.model w xs

private theorem pinArgs_eval (s : Layout n width c nE nM) (w : Tensor (Data s)) (ε : Tensor R0)
    (xs : Tuple Tensor (Tests s).tail) :
    (pinArgs s).eval (.cons w (.cons ε xs)) = .cons (potentialData s w) (.cons ε .nil) := by
  simp only [pinArgs,dataMap,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  rfl

attribute [local irreducible] Region.Mem

private theorem root_premise (s : Layout n width c nE nM) (w : Tensor (Data s))
    (xs : Tuple Tensor (Tests s)) (hp : ∀ o : Coord [], 0 < xs.get .here o) :
    (certificate s).premise.Mem w xs := by
  have pre := ReductionAdjoint.positive_premise s.base (root s w) xs hp
  let p := AppendBlock.baseArgs (ReductionAdjoint.width s.base)
    (AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s.base)) (Tests s)
  have ev := baseArgs_eval (a := ReductionAdjoint.width s.base)
    (b := AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s.base)) (root s w) xs
  have red : (ReductionAdjoint.certificate s.base).premise.Mem (root s w) xs :=
    (pull_mem p (FrozenEnclosureCandidate.certificate s.base.base).premise _ _ _ _ ev).mpr pre
  exact (pull_mem _ _ _ _ _ _ (rootArgs_eval s w xs)).mpr red

def rootWitness (s : Layout n width c nE nM) (w : (certificate s).witness) :
    (ReductionAdjoint.certificate s.base).witness :=
  ⟨root s w.val,fun xs h => by
    have ev := rootArgs_eval s w.val xs
    have pass := w.property xs ((pull_mem _ _ _ _ _ _ ev).mpr h)
    simp only [certificate,Region.inter_mem] at pass
    exact (pull_mem _ _ _ _ _ _ ev).mp pass.1⟩

def modelWitness (s : Layout n width c nE nM) (w : (certificate s).witness) :
    (ModelLink.certificate (modelLayout s) s.weights s.forms (modes s) (modelPins s)).witness :=
  ⟨modelView s w.val,fun xs h => by
    have pos := ModelLink.slack_of_premise (modelLayout s) s.weights s.forms (modes s) (modelPins s)
      (modelView s w.val) xs h
    have pass := w.property xs (root_premise s w.val xs pos)
    simp only [certificate,Region.inter_mem] at pass
    exact (pull_mem _ _ _ _ _ _ (modelArgs_eval s w.val xs)).mp pass.2.1⟩

def pinWitness (s : Layout n width c nE nM) (w : (certificate s).witness) :
    (InstanceDataPins.certificate (LinkedPins.pinLayout s.base.base)).witness := by
  refine ⟨potentialData s w.val,?_⟩
  intro ts h
  cases ts with | cons ε tail =>
    cases tail
    have he : ∀ o, 0 < ε o := by unfold Region.Mem at h; exact h.1
    let z : Tuple Tensor (Tests s).tail := .cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
        (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))))
    have pass := w.property _ (root_premise s w.val (.cons ε z) he)
    simp only [certificate,Region.inter_mem] at pass
    exact (pull_mem _ _ _ _ _ _ (pinArgs_eval s w.val ε z)).mp pass.2.2

set_option maxHeartbeats 1400000 in
/-- The full instance refers to the cumulative reduction decoder and its
actual pin-dependent target. All of the preceding reduction checks are
preserved on that very same data object. -/
theorem instance_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n width c nE nM) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) :
    let d := decodedData s w.val reps D count B
    let X := instanceData s w.val
    ReductionAdjoint.Checks d X (ReductionAdjoint.numbers s.base (root s w.val) N)
      (ReductionAdjoint.reduction s.base (root s w.val) B) ∧
      Instance.IsInstanceEntry d X ∧ Bridge.IsModeClass d.cert.symmetries d.azimuthOrder := by
  intro d X
  let q := paperInstance s w.val
  let r := root s w.val
  let A := ambient s w.val D count
  let rv := rootWitness s w
  have previous := ReductionAdjoint.checks_of_witness regularity agree s.base rv reps A count q N B
  have rows : Instance.IsRowInstance d X.rowWeightMax := previous.base.row_instance
  have azimuth : d.azimuthOrder = 19 := previous.base.azimuth
  have coercivity : d.coercivity = 3/50 := previous.base.cell_constants.coercivity_eq
  let base := ReductionAdjoint.baseData s.base r
  let aa := FrozenEnclosureCandidate.withModel s.base.base.base
    (FrozenEnclosureCandidate.shiftTable s.base.base base) (ReductionAdjoint.ambientData s.base r A)
  let bb := FrozenEnclosureCandidate.withModelNumbers s.base.base base (withQuad s.base r B)
  have pin : Instance.IsPinInstance d :=
    LinkedPins.isPinInstance_of_pins s.base.base (pinWitness s w) reps aa count bb rows.values.mesh_valid azimuth
  let mw := modelWitness s w
  let fw := ModelLink.instanceWitness (modelLayout s) s.weights s.forms (modes s) (modelPins s) mw
  let cw := fullCoupledWitness (rowLayout s) s.weights s.forms (modes s) (modelPins s) fw
  let ww := coupledWeightWitness (rowLayout s) s.weights (modes s) (modelPins s) cw
  have weights : Instance.IsWeightInstance (install d X) X.weights X.epsFrame X.muFrame X.epsSpeed
      X.muSpeed X.epsMirror X.muMirror :=
    weightInstance_of_tables s.weights ww X.rowWeightMax X.actuatorModes s.actuatorRange d coercivity
      (WeightEnclosure.isWeightValues s.weights.weights s.forms
        (fullShapeWitness (rowLayout s) s.weights s.forms (modes s) (modelPins s) fw))
  let ref := ReductionCandidate.reference s.base.base.base (ReductionAdjoint.reductionData s.base r)
  let cell := ReferenceInstantiation.cellData s.base.base.base ref
  have sharedCell : cell = coupledCell (rowLayout s) (instanceView s w.val) :=
    (ReductionView.coupledCell_eq s.base s.model w.val).symm
  have act : X.actuatorModes = (modes s).actuators :=
    candidate_actuatorModes (rowLayout s) cell q
      (fun i => (s.weights.weights.eps i).modes) (fun i => (s.weights.weights.mu i).modes)
  have checked := isInstanceEntry d X (modes s) (modeValid_of_witness _
      (modeWitness (rowLayout s) (modes s) (coupledCellWitness (rowLayout s) s.weights (modes s) (modelPins s) cw)))
    azimuth act rfl (decodeWeights_eps_modes s.weights.weights _) (decodeWeights_mu_modes s.weights.weights _)
    rows pin weights
  have coupling := coupled_cMu (rowLayout s) s.weights (modes s) (modelPins s) cw
  change (weightData s w.val (vecCoord s.weights.weights.cMu)).re =
    ShiftEnclosure.packedEntry
      (RowActuators.shiftTable (rowLayout s)
        (ShapeCandidate.baseData (rowLayout s) (coupledCell (rowLayout s) (instanceView s w.val))))
      0 ScalarField.cMu.column at coupling
  have retain : install d X = d := by
    apply install_eq d X _ rfl
    funext seed
    change {q.weights.pieces (q.epsFrame seed) (q.muFrame seed) q.epsSpeed q.muSpeed with
      cμ := ShiftEnclosure.packedEntry
        (RowActuators.shiftTable (rowLayout s) (ShapeCandidate.baseData (rowLayout s) cell))
        0 ScalarField.cMu.column} = _
    rw [sharedCell, ← coupling]
    rfl
  exact ⟨previous,retain ▸ checked⟩

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction
