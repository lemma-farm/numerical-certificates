import Certificate.CellConstants
import Translation.ShapeCandidateData

namespace AlpogeBuckmaster.Translation.CellConstants

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open RowActuators (Layout)
open ShapeCandidate (Data Tests decodedData)
noncomputable section

attribute [local irreducible] Region.Mem

/-- Forget the extra weight check while retaining the very same packed data. -/
def shapeWitness (s : Layout n) (w : (certificate s).witness) :
    (ShapeCandidate.certificate s).witness := by
  refine ⟨w.val, fun xs hp => ?_⟩
  have h := w.property xs hp
  simp only [certificate, Region.inter_mem] at h
  exact h.1

private theorem shiftInput_eval (s : Layout n) (w : Tensor (Data s)) :
    (ShapeCandidate.shiftInput s).eval (.cons w .nil) =
      .cons (RowActuators.shiftTable s (ShapeCandidate.baseData s w)) .nil := by
  rw [ShapeCandidate.shiftInput, TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval]
  rfl

private theorem weightArgs_eval (s : Layout n) (w : Tensor (Data s)) (ε r z v q σ y h) :
    let xs : Tuple Tensor (Tests s) := .cons ε (.cons r (.cons z (.cons v (.cons q (.cons σ (.cons y (.cons h .nil)))))))
    let shift := RowActuators.shiftTable s (ShapeCandidate.baseData s w)
    (weightArgs s).eval (.cons w xs) = .cons (ShiftEnclosure.scalarData s.rowShift.shift shift) (.cons ε .nil) := by
  dsimp only [weightArgs]
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change (sliceScalarArgs s.rowShift.shift).eval
    (((ShapeCandidate.shiftInput s).eval (.cons w .nil)).append (.cons ε .nil)) = _
  rw [shiftInput_eval]
  rfl

private def weightWitness (s : Layout n) (w : (certificate s).witness) : weightCertificate.witness := by
  let shift := RowActuators.shiftTable s (ShapeCandidate.baseData s w.val)
  refine ⟨ShiftEnclosure.scalarData s.rowShift.shift shift, ?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs
  let tests : Tuple Tensor (Tests s) := .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))
  have premise : (certificate s).premise.Mem w.val tests := by
    unfold Region.Mem at hp ⊢
    exact hp
  have conclusion := w.property tests premise
  simp only [certificate, Region.inter_mem] at conclusion
  have weight := conclusion.2
  unfold Region.Mem at weight ⊢
  rw [TensorMap.pipeMaps_eval, weightArgs_eval] at weight
  exact weight

theorem weight_eq (s : Layout n) (w : (certificate s).witness) :
    ShiftEnclosure.packedEntry (RowActuators.shiftTable s (ShapeCandidate.baseData s w.val)) 0
      ScalarField.weight.column = 39 / 50 := by
  rw [← ShiftEnclosure.scalarData_value s.rowShift.shift _ .weight]
  exact fixed_of_checks_witness (weightWitness s w) .weight 39 50 (by
    intro lower
    cases lower <;> simp [weightChecks])

/-- The six cell clauses fixed by the mesh and scalar part of the candidate. -/
structure Holds (D : CellLayerData k C nE nM) (rowWeightMax : ℝ) : Prop where
  weightFn_eq : D.cert.weightFn = fun _ => 39 / 50
  coercivity_eq : D.coercivity = 3 / 50
  pinWeight_eq : D.pinWeight = 1000
  mesh_valid : IsCellMesh D.mesh
  azimuth_ge : 3 ≤ D.azimuthOrder
  rowWeightMax_eq : rowWeightMax = 400 * (1 + 2 ^ (-18 : ℤ))

/-- The constant weight, fixed scalars, azimuth order and mesh validity hold on
the same data returned by the shape decoder. -/
theorem cellConstants_of_witness (s : Layout n) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (count : D.mesh.count = n) (F : GivenShapeEntry s.rowShift.shift.chart.parameters) :
    let base := ShapeCandidate.baseData s w.val
    Holds (decodedData s w.val reps D count F) (RowInstance.weightCap s.rowShift (RowActuators.rowData s base)) := by
  intro base
  let shape := shapeWitness s w
  let joint := RowActuators.rowShiftWitness s (ShapeCandidate.baseWitness s shape)
  let shift := RowShift.shiftWitness s.rowShift joint
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (fun _ => ShiftEnclosure.packedEntry
      (ShapeValues.shiftData s.rowShift.shift (ShapeCandidate.shapeData s w.val)) 0 ScalarField.weight.column) = _
    rw [ShapeCandidate.shift_eq, weight_eq s w]
  · exact ShiftEnclosure.scalar_fixed s.rowShift.shift shift .coercivity 3 50 (by decide)
  · have fixed := ShiftEnclosure.scalar_fixed s.rowShift.shift shift .pinWeight 1000 1 (by decide)
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using! fixed
  · exact RowFamily.mesh_valid s.rowShift.rows (RowShift.rowWitness s.rowShift joint)
  · change 3 ≤ 19
    decide
  · have cap := RowShift.weight_cap_fixed s.rowShift joint
    rw [RowShift.shared_weight_cap] at cap
    have eq : 400 * (1 + 1 / (2 : ℝ)^18) = 400 * (1 + 2 ^ (-18 : ℤ)) := by norm_num
    exact cap.trans eq

end
end AlpogeBuckmaster.Translation.CellConstants
