import Certificate.RowActuators
import Translation.RowInstance
import Translation.ActuatorSupport

namespace AlpogeBuckmaster.Translation.RowActuators
open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CertCell.GivenShape
noncomputable section

def rowData (s : Layout n) (w : Tensor (Data s)) : Tensor (RowShift.Data s.rowShift) :=
  ((rowInput s).eval (.cons w .nil)).get .here

attribute [local irreducible] Region.Mem

private theorem checks (s : Layout n) (w : Tensor (Data s)) (ε r z v q σ y h) :
    let xs : Tuple Tensor (Tests s) := .cons ε (.cons r (.cons z (.cons v (.cons q (.cons σ (.cons y (.cons h .nil)))))))
    (certificate s).conclusion.Mem w xs ↔
      (RowInstance.certificate s.rowShift).conclusion.Mem (rowData s w) xs ∧
      (ActuatorSupport.certificate (supportLayout s)).conclusion.Mem w (.cons ε (.cons r (.cons z .nil))) := by
  dsimp only
  simp only [certificate,Region.inter_mem]
  unfold Region.Mem
  simp only [TensorMap.pipeMaps_eval]
  rfl

/-- The row instance receives its packed prefix and every original test. -/
def rowInstanceWitness (s : Layout n) (w : (certificate s).witness) :
    (RowInstance.certificate s.rowShift).witness := by
  refine ⟨rowData s w.val,?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs with | cons r xs =>
  cases xs with | cons z xs =>
  cases xs with | cons v xs =>
  cases xs with | cons q xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs with | cons h xs =>
  cases xs
  apply ((checks s w.val ε r z v q σ y h).mp (w.property _ ?_)).1
  unfold Region.Mem at hp ⊢
  exact hp

/-- The original row and shift checks follow from the stronger row instance. -/
def rowShiftWitness (s : Layout n) (w : (certificate s).witness) :
    (RowShift.certificate s.rowShift).witness :=
  RowInstance.rowShiftWitness s.rowShift (rowInstanceWitness s w)

/-- Extend each actuator test by zero row and shift seeds. The actuator
certificate retains the entire packed candidate, including its mesh prefix. -/
def actuatorWitness (s : Layout n) (w : (certificate s).witness) :
    (ActuatorSupport.certificate (supportLayout s)).witness := by
  refine ⟨w.val,?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs with | cons r xs =>
  cases xs with | cons z xs =>
  cases xs
  apply ((checks s w.val ε r z (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0)).mp (w.property _ ?_)).2
  unfold Region.Mem at hp ⊢
  exact hp

/-- The cover sees exactly the walls of the row mesh, for every packed candidate. -/
theorem walls_eq (s : Layout n) (w : Tensor (Data s)) :
    (((supportLayout s).walls).eval (.cons w .nil)).get .here =
      RowFamily.meshData s.rowShift.rows (RowShift.rowData s.rowShift (rowData s w)) := by
  change ((walls s).eval (.cons w .nil)).get .here = _
  rw [walls,TensorMap.pipeMaps_eval]
  rfl

def decodedMesh (s : Layout n) (w : Tensor (Data s)) : CellMesh :=
  CellMesh.decodeMesh s.rowShift.mesh (RowFamily.meshData s.rowShift.rows (RowShift.rowData s.rowShift (rowData s w)))

def fieldAddress (s : Layout n) (i : Fin s.rowShift.shift.chart.parameters) (j : Fin (s.actuator i).width) :
    Fin (rowShiftWidth s + 1 + s.actuatorWidth) :=
  ⟨fieldOffset s i + j.val, by
    have hj := j.isLt
    have hf := s.fieldFits i
    unfold fieldOffset
    omega⟩

/-- Each decoded field coordinate reads the real part at its specified address. -/
theorem field_entry (s : Layout n) (w : Tensor (Data s)) (i : Fin s.rowShift.shift.chart.parameters)
    (j : Fin (s.actuator i).width) :
    (((supportLayout s).field i).eval (.cons w .nil)).get .here (vecCoord j) =
      (w (vecCoord (fieldAddress s i j))).re := by
  let slot : Slot [Data s] (Data s) := .here
  let addr := fieldAddress s i j
  change (∑ a : Coord [rowShiftWidth s+1+s.actuatorWidth],
      (((if (a 0).val-((fieldOffset s i : ℤ)+j.val)=0 then 1 else 0 : ℤ) : ℝ) * (w a).re)) = _
  rw [← Nat.cast_add]
  exact CellRows.endpoint_eval slot (.cons w .nil) addr (fun u => Fin.elim0 u)

/-- The radius is the real part of the single coordinate immediately after the row and shift prefix. -/
theorem radius_entry (s : Layout n) (w : Tensor (Data s)) :
    ActuatorSupport.supportRadius (supportLayout s) w =
      (w (vecCoord ⟨rowShiftWidth s,by omega⟩)).re := by
  let slot : Slot [Data s] (Data s) := .here
  let index : Fin (rowShiftWidth s + 1 + s.actuatorWidth) := ⟨rowShiftWidth s,by omega⟩
  change (CellRows.endpoint slot index.val).eval (.cons w .nil) (fun u => Fin.elim0 u) =
    (w (vecCoord index)).re
  exact CellRows.endpoint_eval slot (.cons w .nil) index _

/-- The paper's actuator predicates hold with the same decoded mesh used by
the row and shift certificate. -/
theorem actuator_support
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) (mesh : D.mesh = decodedMesh s w.val) :
    ActuatorSupportFacts (ActuatorSupport.withActuators (supportLayout s) w.val D F)
      (ActuatorSupport.shapeEntry (supportLayout s) w.val F)
      (ActuatorSupport.supportRadius (supportLayout s) w.val) := by
  apply ActuatorSupport.actuatorSupportFacts regularity (supportLayout s) (actuatorWitness s w) D F
  exact mesh.trans (congrArg (CellMesh.decodeMesh s.rowShift.mesh) (walls_eq s w.val).symm)

end
end AlpogeBuckmaster.Translation.RowActuators
