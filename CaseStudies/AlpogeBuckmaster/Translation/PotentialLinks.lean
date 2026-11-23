import Certificate.PotentialLinks
import Translation.AdjointLinks
import Translation.PotentialEntries

namespace AlpogeBuckmaster.Translation.PotentialLinks

open NumericalCertificates PotentialEntry ProfileField
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open Breakdown.AdjointDefect Breakdown.CellLayerSystem
open private liftRefs inputRefs from NumericalCertificates.DSL
open private dataMap pull from Certificate.AppendBlock
open private baseArgs_eval pull_mem select_lift select_all one from Translation.AppendBlock
noncomputable section

def linksData (s : Layout P n) (w : Tensor P) := read s.links w

private theorem base_eval (s : Layout P n) (w : Tensor P) (xs : Tuple Tensor (Tests s)) :
    (baseArgs s).eval (.cons w xs) = .cons (linksData s w) xs := by
  simp only [baseArgs, dataMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((s.links.eval (.cons w .nil)).append (selectTensors (.cons w xs) (liftRefs _ (inputRefs _)))) = _
  rw [select_lift, select_all, one ((s.links.eval _))]
  rfl

attribute [local irreducible] Region.Mem

def linksWitness (s : Layout P n) (w : (certificate s).witness) : (AdjointLinks.certificate s.base).witness :=
  ⟨linksData s w.val, fun xs hp => by
    have pass := w.property xs ((pull_mem _ _ _ _ _ _ (base_eval s w.val xs)).2 hp)
    exact (pull_mem _ _ _ _ _ _ (base_eval s w.val xs)).1 ((Region.inter_mem _ _ _ _).1 pass).1⟩

private theorem links_premise (s : AdjointCandidate.Layout n) (w : Tensor (AdjointLinks.Data s))
    (ε : Tensor R0) (xs : Tuple Tensor (AdjointLinks.Tests s).tail) (he : ∀ o, 0 < ε o) :
    (AdjointLinks.certificate s).premise.Mem w (.cons ε xs) := by
  change (pull (AppendBlock.baseArgs (AdjointLinks.prefixWidth s)
      (AdjointLinks.coefficientWidth (AdjointLinks.parameters s)) _) (AdjointCandidate.certificate s).premise).Mem
      w (.cons ε xs)
  apply (pull_mem _ _ _ _ _ _ (baseArgs_eval w (.cons ε xs))).2
  unfold Region.Mem AdjointCandidate.certificate
  change (∀ o, 0 < ε o) ∧ True
  exact ⟨he, trivial⟩

/-- The potential block uses the parent's exact candidate and slack, and
zero seeds extend this scalar slack to the other link tests. -/
def potentialWitness (s : Layout P n) (w : (certificate s).witness) :
    (PotentialEntry.certificate (potentialLayout s)).witness := by
  refine ⟨w.val, ?_⟩
  intro ys hp
  cases ys with | cons ε tail =>
  cases tail
  have he := (positiveSlack_mem w.val ε).1 hp
  let ts : Tuple Tensor (Tests s).tail := .cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))))
  have base := links_premise s.base (linksData s w.val) ε ts he
  have pass := w.property (.cons ε ts) ((pull_mem _ _ _ _ _ _ (base_eval s w.val (.cons ε ts))).2 base)
  exact (pull_mem (potentialArgs s) _ _ _ _ _
    (show (potentialArgs s).eval (.cons w.val (.cons ε ts)) = .cons w.val (.cons ε .nil) from rfl)).1
      ((Region.inter_mem _ _ _ _).1 pass).2

private theorem mesh_eq (s : Layout P n) (w : Tensor P) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (AdjointLinks.parameters s.base) C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry (AdjointLinks.parameters s.base)) (O : OffsetExpansionEntry (AdjointLinks.parameters s.base)) :
    (AdjointLinks.decodedData s.base (linksData s w) reps D count F O).mesh = decodedMesh (potentialLayout s) w := by
  let base := s.base
  let row := ShapeCandidate.baseData base.base (AdjointCandidate.baseData base (AdjointLinks.baseData base (linksData s w)))
  change RowActuators.decodedMesh base.base row =
    CellMesh.decodeMesh base.base.rowShift.mesh (read (walls s) w)
  rw [walls, read_pipe, read_pipe, read_pipe, read_pipe]
  change RowActuators.decodedMesh base.base row =
    CellMesh.decodeMesh base.base.rowShift.mesh (read (RowActuators.walls base.base) row)
  exact congrArg (CellMesh.decodeMesh base.base.rowShift.mesh) (RowActuators.walls_eq _ _).symm

private theorem withLinks_active (D : CellLayerData k C nE nM) (c : Tensor (AdjointLinks.Coefficients k))
    (O : OffsetExpansionEntry k) :
    (AdjointLinks.withLinksData D c O).cert.adjointSet = D.cert.adjointSet := rfl

private theorem active_eq (s : Layout P n) (w : Tensor P) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (AdjointLinks.parameters s.base) C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry (AdjointLinks.parameters s.base)) (O : OffsetExpansionEntry (AdjointLinks.parameters s.base)) :
    (AdjointLinks.decodedData s.base (linksData s w) reps D count F O).cert.adjointSet = (potentialLayout s).active := by
  unfold AdjointLinks.decodedData
  rw [withLinks_active, AdjointCandidate.decoded_activeSet]
  rfl

/-- The cell pin field, centre potentials, and adjoint coupling refer to the
same decoded mesh, active adjoints, and defect rows. -/
theorem potentialEntries_adjointLinks_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (s : Layout P n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (AdjointLinks.parameters s.base) C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry (AdjointLinks.parameters s.base)) (O : OffsetExpansionEntry (AdjointLinks.parameters s.base))
    (r : Fin (AdjointLinks.parameters s.base) → AdjointDefectEntry (AdjointLinks.parameters s.base)) :
    let v := linksData s w.val
    let initial := withProfilePin (potentialLayout s) w.val ProfileKey.azimuthOrder D
    let d := AdjointLinks.decodedData s.base v reps initial count F O
    let pot := PotentialEntry.decode (potentialLayout s) w.val d.azimuthOrder
    let R := AdjointLinks.decodeProfile s.base v
    let Z := AdjointLinks.decodeAdjoint s.base v
    let A := AdjointLinks.decodeOffset s.base v O
    let r' := withPotentials pot (AdjointLinks.defectEntries R Z (AdjointLinks.coefficients s.base v) A r)
    let d' := withPinData (potentialLayout s) w.val d (mesh_eq s w.val reps initial count F O)
    PotentialEntriesBounded d' pot r' ∧ AdjointEntryLinks d' R Z A r' := by
  intro v initial d pot R Z A r' d'
  have active : d.cert.adjointSet ⊆ (potentialLayout s).active :=
    (active_eq s w.val reps initial count F O).le
  have h := AdjointLinks.adjointLinks s.base v reps initial count F O r
  refine ⟨potentialEntriesBounded_of_witness regularity (potentialLayout s) (potentialWitness s w) d
    (mesh_eq s w.val reps initial count F O) active _, ?_⟩
  exact adjointLinks_withPotentials (potentialLayout s) w.val d
    (mesh_eq s w.val reps initial count F O) pot R Z A _ h

end
end AlpogeBuckmaster.Translation.PotentialLinks
