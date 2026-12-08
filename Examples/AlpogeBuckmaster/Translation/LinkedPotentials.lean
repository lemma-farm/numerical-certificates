import Certificate.LinkedPotentials
import Translation.PotentialEntries
import Translation.ReductionCandidate

namespace AlpogeBuckmaster.Translation.LinkedPotentials
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.AdjointDefect Breakdown.PotentialShape Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open private pull from Certificate.AppendBlock
open private baseArgs_eval pull_mem from Translation.AppendBlock
noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (ReductionCandidate.Data s.base) :=
  AppendBlock.baseData s.extraWidth w

attribute [local irreducible] Region.Mem

private theorem prefix_mem (r : Region (ComplexNode.CVec a) ts) (w : Tensor (AppendBlock.Data a b))
    (xs : Tuple Tensor ts) :
    (pull (AppendBlock.baseArgs a b ts) r).Mem w xs ↔ r.Mem (AppendBlock.baseData b w) xs :=
  pull_mem _ _ _ _ _ _ (baseArgs_eval w xs)

def baseWitness (s : Layout n) (w : (certificate s).witness) : (ReductionCandidate.certificate s.base).witness :=
  ⟨baseData s w.val, fun xs hp =>
    (prefix_mem _ w.val xs).1 ((Region.inter_mem _ _ _ _).1 (w.property xs ((prefix_mem _ w.val xs).2 hp))).1⟩

private theorem positive_premise (s : Layout n) (w : Tensor (Data s)) (ε : Tensor R0)
    (ts : Tuple Tensor (Tests s).tail) (he : ∀ o, 0 < ε o) :
    (certificate s).premise.Mem w (.cons ε ts) := by
  let xs : Tuple Tensor (Tests s) := .cons ε ts
  let b := s.base
  let red := baseData s w
  let ref := AppendBlock.baseData (ReductionCandidate.linksWidth b) red
  let core := AppendBlock.baseData (ReferenceInstantiation.scaledWidth b) ref
  let adj := AppendBlock.baseData (InstantiationCandidate.pressureWidth b) core
  have first : (AdjointCandidate.certificate b.base).premise.Mem adj xs := by
    unfold Region.Mem AdjointCandidate.certificate
    change (∀ o, 0 < ε o) ∧ True
    exact ⟨he,trivial⟩
  have inst : (InstantiationCandidate.certificate b).premise.Mem core xs :=
    (prefix_mem (b := InstantiationCandidate.pressureWidth b) (AdjointCandidate.certificate b.base).premise core xs).2 first
  have reference : (ReferenceInstantiation.certificate b).premise.Mem ref xs :=
    (prefix_mem (b := ReferenceInstantiation.scaledWidth b) (InstantiationCandidate.certificate b).premise ref xs).2 inst
  have reduced : (ReductionCandidate.certificate b).premise.Mem red xs :=
    (prefix_mem (b := ReductionCandidate.linksWidth b) (ReferenceInstantiation.certificate b).premise red xs).2 reference
  exact (prefix_mem (b := s.extraWidth) (ReductionCandidate.certificate b).premise w xs).2 reduced

def potentialWitness (s : Layout n) (w : (certificate s).witness) :
    (PotentialEntry.certificate (potentialLayout s)).witness := by
  refine ⟨w.val,?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs
  have he := (PotentialEntry.positiveSlack_mem w.val ε).1 hp
  let ts : Tuple Tensor (Tests s).tail := .cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))))
  have pre := positive_premise s w.val ε ts he
  have pass := (Region.inter_mem _ _ _ _).1 (w.property _ pre)
  exact (pull_mem (potentialArgs s) _ _ _ _ _ (show
    (potentialArgs s).eval (.cons w.val (.cons ε ts)) = .cons w.val (.cons ε .nil) from rfl)).1 pass.2

def potentials (s : Layout n) (w : Tensor (Data s)) : PotentialEntries (parameters s) :=
  PotentialEntry.decode (potentialLayout s) w ProfileKey.azimuthOrder

/-- Pin matrices are installed before the profile decoder forms its targets.
The ambient mesh count transports the same matrices back to the decoded mesh. -/
def pinAmbient (s : Layout n) (w : Tensor (Data s)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) : CellLayerData (parameters s) C nE nM :=
  let P := (potentials s w).pins
  let A := PotentialEntry.withProfilePin (potentialLayout s) w ProfileKey.azimuthOrder D
  {A with
    pinValues := fun i => cast (congrArg CellMatField count.symm) (P.pinCells i)}

def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :=
  ReductionCandidate.decodedData s.base (baseData s w) reps (pinAmbient s w D count) count B

def reduction (s : Layout n) (w : Tensor (Data s)) (B : ReductionEntries (parameters s)) :
    ReductionEntries (parameters s) :=
  let R := ReductionCandidate.reduction s.base (baseData s w) B
  let p := potentials s w
  {R with potentials := p, adjointDefect := PotentialEntry.withPotentials p R.adjointDefect}

def rowCandidate (s : InstantiationCandidate.Layout n) (w : Tensor (ReductionCandidate.Data s)) :=
  ShapeCandidate.baseData s.base.base (AdjointCandidate.baseData s.base
    (InstantiationCandidate.baseData s (ReductionCandidate.core s w)))

private theorem read_walls_path (base : TensorMap [P] [A]) (reference : TensorMap [A] [B])
    (instantiation : TensorMap [B] [C]) (adjoint : TensorMap [C] [E]) (shape : TensorMap [E] [F])
    (rows : TensorMap [F] [G]) (walls : TensorMap [G] [H]) (w : Tensor P) :
    PotentialEntry.read (base.pipeMaps (reference.pipeMaps (instantiation.pipeMaps
      (adjoint.pipeMaps (shape.pipeMaps (rows.pipeMaps walls)))))) w =
    PotentialEntry.read walls (PotentialEntry.read rows (PotentialEntry.read shape (PotentialEntry.read adjoint
      (PotentialEntry.read instantiation (PotentialEntry.read reference (PotentialEntry.read base w)))))) := by
  simp only [PotentialEntry.read_pipe]

private theorem walls_read (s : Layout n) (w : Tensor (Data s)) :
    PotentialEntry.read (walls s) w =
      PotentialEntry.read (RowActuators.walls s.base.base.base) (rowCandidate s.base (baseData s w)) := by
  let b := s.base
  let base : TensorMap [Data s] [ReductionCandidate.Data b] := AppendBlock.prefixMap (width s) s.extraWidth
  let reference : TensorMap [ReductionCandidate.Data b] [ReferenceInstantiation.Data b] :=
    AppendBlock.prefixMap (ReductionCandidate.width b) (ReductionCandidate.linksWidth b)
  let instantiation : TensorMap [ReferenceInstantiation.Data b] [InstantiationCandidate.Data b] :=
    ReferenceInstantiation.baseInput b
  let adjoint : TensorMap [InstantiationCandidate.Data b] [AdjointCandidate.Data b.base] :=
    AppendBlock.prefixMap (InstantiationCandidate.width b) (InstantiationCandidate.pressureWidth b)
  exact read_walls_path base reference instantiation adjoint (AdjointCandidate.baseInput b.base)
    (ShapeCandidate.baseInput b.base.base) (RowActuators.walls b.base.base) w

private theorem carried_pins {a n k : ℕ} (count : a = n) (p : Fin k → CellMatField n) :
    (fun i => cast (congrArg CellMatField count) (cast (congrArg CellMatField count.symm) (p i))) = p := by
  cases count
  rfl

private theorem partial_geometry (s : InstantiationCandidate.Layout n) (w : Tensor (ReductionCandidate.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (ReductionCandidate.parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (ReductionCandidate.parameters s)) :
    let d := ReductionCandidate.decodedData s w reps D count B
    d.mesh = RowActuators.decodedMesh s.base.base (rowCandidate s w) ∧
    d.cert.adjointSet = AdjointShape.activeSet (AdjointCandidate.adjointLayout s.base) ∧
    HEq d.pinValues (fun i => cast (congrArg CellMatField count) (D.pinValues i)) ∧
      d.cert.pin = D.cert.pin := by
  simp only [ReductionCandidate.decodedData,ReferenceInstantiation.dataWithPressure,
    InstantiationCandidate.dataWithPressure,InstantiationCandidate.withPressure,AdjointCandidate.decodedData,
    ShapeCandidate.decodedData,RowActuators.partialData,ShiftEnclosure.withProfileData,
    ShiftEnclosure.withCoercivityData,ActuatorSupport.withActuators,ShapeValues.withShapeValues,
    ShiftEnclosure.withShiftData,ShiftEnclosure.withParameters,AdjointShape.withAdjointData,
    AdjointLinks.withLinksData,Offset.withOffsetData,RowInstance.withRowData]
  exact ⟨rfl,rfl,HEq.rfl,trivial⟩

/-- The installed pin field is the same field used to build the profile targets. -/
theorem pin_eq (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    (decodedData s w reps D count B).cert.pin = (potentials s w).pins.pinField :=
  (partial_geometry s.base (baseData s w) reps (pinAmbient s w D count) count B).2.2.2

private theorem mesh_eq (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    (decodedData s w reps D count B).mesh = PotentialEntry.decodedMesh (potentialLayout s) w := by
  refine (partial_geometry s.base (baseData s w) reps (pinAmbient s w D count) count B).1.trans ?_
  unfold PotentialEntry.decodedMesh
  change _ = CellMesh.decodeMesh s.base.base.base.rowShift.mesh (PotentialEntry.read (walls s) w)
  let row := rowCandidate s.base (baseData s w)
  let g := s.base.base.base
  have readRow : PotentialEntry.read (RowActuators.walls g) row =
      RowFamily.meshData g.rowShift.rows (RowShift.rowData g.rowShift (RowActuators.rowData g row)) :=
    RowActuators.walls_eq g row
  rw [walls_read,readRow]
  rfl

private theorem pinField_from_pins (d : CellLayerData k C nE nM) (P : PinShapeEntry k)
    (mesh : d.mesh = P.mesh) (azimuth : d.azimuthOrder = P.azimuthOrder) (values : HEq d.pinValues P.pinCells) :
    P.pinField = d.pinField := by
  have transport {m n : ℕ} (h : m = n) (x : Fin k → CellMatField n) (y : Fin k → CellMatField m)
      (same : HEq x y) : x = fun i => cast (congrArg CellMatField h) (y i) := by
    cases h
    exact eq_of_heq same
  have table := transport (congrArg Breakdown.CertCell.CellMesh.count mesh.symm) d.pinValues P.pinCells values
  unfold CellLayerData.pinField
  rw [table,azimuth]
  exact (PotentialEntry.pinField_on_mesh mesh.symm P.pinCells P.azimuthOrder).symm

private theorem pinField_eq (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (azimuth : (decodedData s w reps D count B).azimuthOrder = 19) :
    (potentials s w).pins.pinField = (decodedData s w reps D count B).pinField := by
  let d := decodedData s w reps D count B
  let P := (potentials s w).pins
  have eq := mesh_eq s w reps D count B
  have values : HEq d.pinValues P.pinCells :=
    ((partial_geometry s.base (baseData s w) reps (pinAmbient s w D count) count B).2.2.1).trans
      (heq_of_eq (carried_pins count P.pinCells))
  exact pinField_from_pins d P eq azimuth values

private theorem links_withPotentials (D : CellLayerData k C nE nM) (R : ProfileShapeEntry k)
    (Z : AdjointShapeEntry k) (O : OffsetExpansionEntry k) (P : PotentialEntries k)
    (r : Fin k → AdjointDefectEntry k) (h : AdjointEntryLinks D R Z O r) :
    AdjointEntryLinks D R Z O (PotentialEntry.withPotentials P r) :=
  ⟨h.field_eq,h.coupling_eq,h.fitted_empty,h.centre_eq,h.free_eq,h.centrePeriod_eq,h.periodRate_eq⟩

private theorem potential_facts
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (D : CellLayerData k C nE nM) (mesh : D.mesh = PotentialEntry.decodedMesh s w.val)
    (active : D.cert.adjointSet ⊆ s.active) (azimuth : D.azimuthOrder = 19)
    (r : Fin k → AdjointDefectEntry k)
    (pin : (PotentialEntry.decode s w.val ProfileKey.azimuthOrder).pins.pinField = D.pinField) :
    PotentialEntriesBounded D (PotentialEntry.decode s w.val ProfileKey.azimuthOrder)
      (PotentialEntry.withPotentials (PotentialEntry.decode s w.val ProfileKey.azimuthOrder) r) := by
  have h := PotentialEntry.potentialEntriesBounded_of_witness regularity s w D mesh active r
  rw [azimuth] at h
  exact ⟨h.params_valid,h.series_valid,h.pins_valid,h.centre_eq,h.pins_eq,pin⟩

structure Checks (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries k) : Prop extends ReductionCandidate.PartialChecks D X N B where
  potential_entries : PotentialEntriesBounded D B.potentials B.adjointDefect

private theorem checks_of_partial
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData (parameters s) C nE nM) (N : CoerciveNumbers) (B : ReductionEntries (parameters s))
    (h : ReductionCandidate.PartialChecks (decodedData s w.val reps D count B)
      (ReferenceInstantiation.instanceData s.base (ReductionCandidate.reference s.base (baseData s w.val)) X)
      (ReductionCandidate.numbers s.base (baseData s w.val) N) (ReductionCandidate.reduction s.base (baseData s w.val) B)) :
    Checks (decodedData s w.val reps D count B)
      (ReferenceInstantiation.instanceData s.base (ReductionCandidate.reference s.base (baseData s w.val)) X)
      (ReductionCandidate.numbers s.base (baseData s w.val) N) (reduction s w.val B) := by
  let b := baseData s w.val
  let A := pinAmbient s w.val D count
  let d := decodedData s w.val reps D count B
  let prev := ReductionCandidate.reduction s.base b B
  have azimuth : d.azimuthOrder = 19 := h.azimuth
  have active : d.cert.adjointSet ⊆ (potentialLayout s).active :=
    ((partial_geometry s.base b reps A count B).2.1).le
  let pot : (PotentialEntry.certificate (potentialLayout s)).witness := ⟨w.val,(potentialWitness s w).property⟩
  have hp := potential_facts regularity (potentialLayout s) pot d (mesh_eq s w.val reps D count B)
    active azimuth prev.adjointDefect (pinField_eq s w.val reps D count B azimuth)
  exact ⟨⟨h.azimuth,h.given_shape,h.shape_valueSets,h.coerciveL2_ge,h.coercivePin_ge,h.instantiation,h.shift_numbers,
    links_withPotentials d _ _ _ (potentials s w.val) _ h.adjoint_links,h.cell_constants,h.row_instance⟩,hp⟩

/-- Seven outer conditions and the scaled reference clause hold on one
packed witness. The profile targets use the same decoded pins as the potentials. -/
theorem checks_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData (parameters s) C nE nM) (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) :
    Checks (decodedData s w.val reps D count B)
      (ReferenceInstantiation.instanceData s.base (ReductionCandidate.reference s.base (baseData s w.val)) X)
      (ReductionCandidate.numbers s.base (baseData s w.val) N) (reduction s w.val B) := by
  let checked : (ReductionCandidate.certificate s.base).witness := ⟨baseData s w.val,(baseWitness s w).property⟩
  exact checks_of_partial regularity s w reps D count X N B
    (ReductionCandidate.partialChecks_of_witness regularity agree s.base checked reps (pinAmbient s w.val D count) count X N B)

end
end AlpogeBuckmaster.Translation.LinkedPotentials
