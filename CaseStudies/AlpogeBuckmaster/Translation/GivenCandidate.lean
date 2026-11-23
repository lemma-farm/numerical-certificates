import Certificate.GivenCandidate
import Translation.AppendBlock
import Translation.GivenCandidateData
import Translation.ScaledReference

namespace AlpogeBuckmaster.Translation.GivenCandidate
open NumericalCertificates
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open RowActuators (Layout)
open private pull from Certificate.AppendBlock
open private baseArgs_eval blockArgs_eval pull_mem from Translation.AppendBlock
open private shiftInput_eval from Translation.CellConstants
noncomputable section

def cellData (s : Layout n) (w : Tensor (Data s)) : Tensor (CellData s) :=
  AppendBlock.baseData (scaledWidth s) w

def scaledData (s : Layout n) (w : Tensor (Data s)) : Tensor (ScaledReference.Data (chart s) (members s)) :=
  AppendBlock.blockData (cellWidth s) w

def ordinaryData (s : Layout n) (w : Tensor (Data s)) : Tensor (ProfileField.Data (chart s) (members s)) :=
  ShiftEnclosure.referenceData s.rowShift.shift (RowActuators.shiftTable s (ShapeCandidate.baseData s (cellData s w)))

private theorem referenceInput_eval (s : Layout n) (w : Tensor (Data s)) :
    (referenceInput s).eval (.cons w .nil) = .cons (ordinaryData s w) .nil := by
  have selected : (AppendBlock.prefixMap (cellWidth s) (scaledWidth s)).eval (.cons w .nil) =
      .cons (cellData s w) .nil := rfl
  rw [referenceInput, TensorMap.pipeMaps_eval]
  erw [TensorMap.pipeMaps_eval, selected, shiftInput_eval]
  rfl

attribute [local irreducible] referenceInput

private theorem referenceArgs_eval (s : Layout n) (w : Tensor (Data s))
    (ε : Tensor R0) (xs : Tuple Tensor (Tests s).tail) :
    (referenceArgs s).eval (.cons w (.cons ε xs)) =
      .cons (ordinaryData s w) (.cons (scaledData s w) (.cons ε .nil)) := by
  rw [referenceArgs]
  erw [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, blockArgs_eval]
  change ((referenceInput s).eval (.cons w .nil)).append (.cons (scaledData s w) (.cons ε .nil)) = _
  rw [referenceInput_eval]
  rfl

attribute [local irreducible] Region.Mem ScaledReference.region

/-- Keep the exact checked prefix and all its universally quantified tests. -/
def cellWitness (s : Layout n) (w : (certificate s).witness) : (CellConstants.certificate s).witness := by
  refine ⟨cellData s w.val, fun xs hp => ?_⟩
  have args := baseArgs_eval (a := cellWidth s) (b := scaledWidth s) w.val xs
  have pre : (certificate s).premise.Mem w.val xs := (pull_mem _ _ _ _ _ _ args).mpr hp
  have pass := w.property xs pre
  simp only [certificate, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ args).mp pass.1

/-- The ordinary table is exactly the reference already checked by the shift
certificate and used to evaluate the reference field. -/
def ordinaryWitness (s : Layout n) (w : (certificate s).witness) :
    (ProfileField.certificate (chart s) (members s)).witness := by
  let cell := CellConstants.shapeWitness s (cellWitness s w)
  let row := RowActuators.rowShiftWitness s (ShapeCandidate.baseWitness s cell)
  let ref := ShiftEnclosure.referenceWitness s.rowShift.shift (RowShift.shiftWitness s.rowShift row)
  have same : ref.val = ordinaryData s w.val := rfl
  exact ⟨ordinaryData s w.val, same ▸ ref.property⟩

theorem scaled_pass (s : Layout n) (w : (certificate s).witness) (ε : ℝ) (hε : 0 < ε) :
    (ScaledReference.region (chart s) (members s)).Mem (ordinaryData s w.val)
      (.cons (scaledData s w.val) (.cons (fun _ => ε) .nil)) := by
  let slack : Tensor R0 := fun _ => ε
  let xs : Tuple Tensor (Tests s).tail := .cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))))
  let tests : Tuple Tensor (Tests s) := .cons slack xs
  have hp : (CellConstants.certificate s).premise.Mem (cellData s w.val) tests := by
    unfold CellConstants.certificate ShapeCandidate.certificate Region.Mem
    change (∀ o, 0 < slack o) ∧ True
    exact ⟨fun _ => hε, trivial⟩
  have pre : (certificate s).premise.Mem w.val tests :=
    (pull_mem _ _ _ _ _ _
      (baseArgs_eval (a := cellWidth s) (b := scaledWidth s) w.val tests)).mpr hp
  have pass := w.property tests pre
  simp only [certificate, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ (referenceArgs_eval s w.val slack xs)).mp pass.2

def scaledReference (s : Layout n) (w : Tensor (Data s)) : ScaledJetData :=
  ScaledReference.decode (chart s) (members s) (scaledData s w)

/-- The scaled model agrees with the reference used in the shift checks. All
given-shape, fixed cell and previous shape conditions hold on the same data. -/
theorem of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers) :
    Holds s (cellData s w.val) reps D count X N (scaledReference s w.val) := by
  have scaled := ScaledReference.sound (chart s) (members s) (ordinaryData s w.val)
    (scaledData s w.val) (scaled_pass s w)
  exact of_cell_witness regularity agree s (cellWitness s w) reps D count X N
    (scaledReference s w.val) scaled.1 scaled.2

end
end AlpogeBuckmaster.Translation.GivenCandidate
