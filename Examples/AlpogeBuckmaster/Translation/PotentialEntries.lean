import Certificate.PotentialEntries
import Translation.PotentialPins
import Translation.PotentialSeries
import Translation.PotentialCyl
import Translation.CompactField
import Translation.OriginShape

namespace AlpogeBuckmaster.Translation.PotentialEntry

open NumericalCertificates ProfileField Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.AdjointDefect Breakdown.PotentialShape Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
noncomputable section

def decodedMesh (s : Layout P n k) (w : Tensor P) : Breakdown.CertCell.CellMesh :=
  CellMesh.decodeMesh s.mesh (read s.walls w)

def decodePinShape (s : Layout P n k) (w : Tensor P) (azimuth : ℕ) : PinShapeEntry k where
  mesh := decodedMesh s w
  azimuthOrder := azimuth
  pinCells i := decodePinCells (s.pinCells i) w
  cells i := PotentialCyl.decode (cylindrical s i) w
  cellMesh := read s.meshRadius w (fun i => Fin.elim0 i)
  cellSupport := read s.supportRadius w (fun i => Fin.elim0 i)
  params i := let g := s.generator i
    shapeParams g.chart (g.members.map CompactMember.rep) (read g.data w)
  generators i := let g := s.generator i
    (givenJets g.chart (g.members.map CompactMember.rep) (read g.data w)).model
  edge i := let g := s.generator i
    read g.data w (vecCoord g.edge)

def decode (s : Layout P n k) (w : Tensor P) (azimuth : ℕ) : PotentialEntries k where
  series i := PotentialSeries.decode (s.series i) w
  params i := let c := s.seriesChart i
    shapeParams c.chart [] (read c.data w)
  pins := decodePinShape s w azimuth

/-- Supply the decoded pin field before the profile decoder computes its
pin pairings, while the ambient cell-indexed data still use their original mesh. -/
def withProfilePin (s : Layout P n k) (w : Tensor P) (azimuth : ℕ) (D : CellLayerData k C nE nM) :
    CellLayerData k C nE nM :=
  { D with cert := { D.cert with pin := (decodePinShape s w azimuth).pinField } }

/-- Set both paper views of the pin matrix to the field from the decoded
cell coefficients on the common physical mesh. -/
def withPinData (s : Layout P n k) (w : Tensor P) (D : CellLayerData k C nE nM)
    (mesh : D.mesh = decodedMesh s w) : CellLayerData k C nE nM :=
  let R := decodePinShape s w D.azimuthOrder
  { D with
    cert := { D.cert with pin := R.pinField }
    pinValues := fun i => cast (congrArg CellMatField
      (congrArg Breakdown.CertCell.CellMesh.count mesh.symm)) (R.pinCells i) }

theorem installed_pinField (s : Layout P n k) (w : Tensor P) (D : CellLayerData k C nE nM)
    (mesh : D.mesh = decodedMesh s w) :
    (withPinData s w D mesh).pinField = (decodePinShape s w D.azimuthOrder).pinField :=
  pinField_on_mesh mesh.symm (decodePinShape s w D.azimuthOrder).pinCells D.azimuthOrder

theorem installed_pin (s : Layout P n k) (w : Tensor P) (D : CellLayerData k C nE nM)
    (mesh : D.mesh = decodedMesh s w) :
    (withPinData s w D mesh).cert.pin = (withPinData s w D mesh).pinField :=
  (installed_pinField s w D mesh).symm

/-- Install the same decoded potential and pin fields in each defect row. -/
def withPotentials (p : PotentialEntries k) (r : Fin k → AdjointDefectEntry k) :
    Fin k → AdjointDefectEntry k :=
  fun i => { r i with centrePotential := (p.series i).toPotentialData (p.params i), pins := p.pins.pinData }

/-- The link equations use the same rows after installing their potential
fields and replacing the pin matrix. -/
theorem adjointLinks_withPotentials (s : Layout P n k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (mesh : D.mesh = decodedMesh s w) (p : PotentialEntries k)
    (R : ProfileShapeEntry k) (Z : AdjointShapeEntry k) (O : OffsetExpansionEntry k)
    (r : Fin k → AdjointDefectEntry k) (h : AdjointEntryLinks D R Z O r) :
    AdjointEntryLinks (withPinData s w D mesh) R Z O (withPotentials p r) :=
  ⟨h.field_eq, h.coupling_eq, h.fitted_empty, h.centre_eq, h.free_eq, h.centrePeriod_eq, h.periodRate_eq⟩

attribute [local irreducible] Region.Mem

private theorem checked (s : Layout P n k) (w : (certificate s).witness) (r : Region P [R0])
    (hr : r ∈ checks s) (ε : Tensor R0) (he : ∀ o, 0 < ε o) :
    r.Mem w.val (.cons ε .nil) := by
  have h := w.property (.cons ε .nil) ((positiveSlack_mem w.val ε).2 he)
  exact member_mem (checks s) _ _ _ h r hr

private theorem series_mem (s : Layout P n k) (i : Fin k) (hi : i ∈ s.active) :
    seriesCheck s i ∈ checks s := by
  simp only [checks, List.singleton_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inl (Or.inr ⟨i, ⟨List.mem_finRange i, decide_eq_true hi⟩, rfl⟩)

private theorem pin_mem (s : Layout P n k) (i : Fin k) : pinCheck s i ∈ checks s := by
  simp only [checks, List.singleton_append, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inr ⟨i, List.mem_finRange i, rfl⟩

private def restrictWitness (c : Certificate P [R0]) (w : Tensor P)
    (premise : c.premise = positiveSlack P)
    (pass : ∀ ε : Tensor R0, (∀ o, 0 < ε o) → c.conclusion.Mem w (.cons ε .nil)) :
    c.witness := by
  refine ⟨w, ?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs
  rw [premise, positiveSlack_mem] at hp
  exact pass ε hp

def meshWitness (s : Layout P n k) (w : (certificate s).witness) : (CellMesh.certificate s.mesh).witness :=
  viewWitness s.walls (CellMesh.certificate s.mesh) w.val rfl
    (checked s w (meshCheck s) (by simp [checks]))

def chartWitness (s : Layout P n k) (w : (certificate s).witness) (i : Fin k) (hi : i ∈ s.active) :
    (chartCertificate (s.seriesChart i)).witness :=
  viewWitness (s.seriesChart i).data (chartCertificate (s.seriesChart i)) w.val rfl fun ε he =>
    ((Region.inter_mem _ _ _ _).mp (checked s w (seriesCheck s i) (series_mem s i hi) ε he)).1

def seriesWitness (s : Layout P n k) (w : (certificate s).witness) (i : Fin k) (hi : i ∈ s.active) :
    (PotentialSeries.certificate (s.series i)).witness :=
  restrictWitness (PotentialSeries.certificate (s.series i)) w.val rfl fun ε he =>
    ((Region.inter_mem _ _ _ _).mp (checked s w (seriesCheck s i) (series_mem s i hi) ε he)).2

def cylindricalWitness (s : Layout P n k) (w : (certificate s).witness) (i : Fin k) :
    (PotentialCyl.certificate (cylindrical s i)).witness :=
  restrictWitness (PotentialCyl.certificate (cylindrical s i)) w.val rfl fun ε he =>
    ((Region.inter_mem _ _ _ _).mp (checked s w (pinCheck s i) (pin_mem s i) ε he)).1

def generatorWitness (s : Layout P n k) (w : (certificate s).witness) (i : Fin k) :
    (generatorCertificate (s.generator i)).witness :=
  viewWitness (s.generator i).data (generatorCertificate (s.generator i)) w.val rfl fun ε he =>
    ((Region.inter_mem _ _ _ _).mp (checked s w (pinCheck s i) (pin_mem s i) ε he)).2

/-- Recover the compact pin potentials and generators from their checked
tables. The general jet regularity implication supplies the generators'
time-field regularity, and the compact certificate supplies their support. -/
theorem pinShape_valid
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (s : Layout P n k) (w : (certificate s).witness) (azimuth : ℕ) :
    IsPinShapeEntry (decodePinShape s w.val azimuth) where
  mesh_valid := CellMesh.isCellMesh_of_witness s.mesh (meshWitness s w)
  cells_valid i := PotentialCyl.decoded_valid (cylindrical s i) (cylindricalWitness s w i)
  params_valid i := shapeParams_valid _ _ (compactField_base _ _ _ (generatorWitness s w i))
  generators_valid i := compactField_of_jet_regularity regularity _ _ _ (generatorWitness s w i)
  generators_break i := (compactField_support _ _ _ (generatorWitness s w i)).2.2.1

/-- Recover the paper's potential entries after installing the decoded
potential and pin fields in the same defect rows and cell data. -/
theorem potentialEntriesBounded_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (s : Layout P n k) (w : (certificate s).witness) (D : CellLayerData k C nE nM)
    (mesh : D.mesh = decodedMesh s w.val) (active : D.cert.adjointSet ⊆ s.active)
    (r : Fin k → AdjointDefectEntry k) :
    PotentialEntriesBounded (withPinData s w.val D mesh) (decode s w.val D.azimuthOrder)
      (withPotentials (decode s w.val D.azimuthOrder) r) where
  params_valid i hi := shapeParams_valid _ _ (chartWitness s w i (active hi))
  series_valid i hi := PotentialSeries.valid (s.series i) (seriesWitness s w i (active hi))
  pins_valid := pinShape_valid regularity s w D.azimuthOrder
  centre_eq _ _ := rfl
  pins_eq _ _ := rfl
  pinField_eq := (installed_pinField s w.val D mesh).symm

end
end AlpogeBuckmaster.Translation.PotentialEntry
