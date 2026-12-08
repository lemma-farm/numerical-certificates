import Translation.InstanceScalarsNontrivial

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
open private root_aligned scalar_aligned from Translation.InstanceScalarsNontrivial
noncomputable section

section
variable (s : Layout n width c e m) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
  (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n) (N : CoerciveNumbers)
  (B : ReductionEntries (parameters s))

attribute [local irreducible] ShiftEnclosure.packedEntry FrozenEnclosureCandidate.shiftTable
  Region.Mem

private theorem columns (u : Tensor (InstanceData.Reduction.Data s))
    (twist : let v := ReductionScalars.baseShape s.base (InstanceData.Reduction.root s u)
      CertificateScalars.value (shape s) v .twist = 1 ∨ CertificateScalars.value (shape s) v .twist = 2)
    (f : ScalarField) :
    let r := InstanceData.Reduction.root s u
    let v := ReductionScalars.baseShape s.base r
    CertificateScalars.value (shape s) v f = f.valueOf
      (InstanceData.Reduction.decodedData s u reps (CertificateScalars.ambientData (shape s) v D) count B)
      (InstanceData.Reduction.instanceData s u) (ReductionAdjoint.numbers s.base r N)
      (ReductionAdjoint.reduction s.base r B) := by
  intro r v
  cases f
  case modelFormBound =>
    change _ = ShiftEnclosure.packedEntry
      (FrozenEnclosureCandidate.shiftTable s.base.base (ReductionAdjoint.baseData s.base r)) 0 _
    rw [FrozenEnclosureCandidate.shiftTable_eq]
    rfl
  case twist => exact (CertificateScalars.decodeTwist_cast twist).symm
  all_goals rfl

set_option maxHeartbeats 700000 in
/-- Every scalar inequality uses the records returned by the full instance decoder. -/
theorem scalarBounds :
    let u := (instanceWitness s w).val
    ScalarBoundsOn (decodedData s w reps D count B) (InstanceData.Reduction.instanceData s u)
      (ReductionAdjoint.numbers s.base (rootWitness s w).val N)
      (ReductionAdjoint.reduction s.base (rootWitness s w).val B) := by
  let v := scalarWitness s w
  let z := CertificateScalars.shiftWitness (shape s) v
  let raw := rawShape s w.val
  have same : v.val = raw := scalar_aligned s w
  have twist := CertificateScalars.twist_value (shape s) v
  rw [same] at twist
  apply scalarBoundsOn_of_witness _ _ _ _ (ShiftEnclosure.scalarWitness (shape s).rowShift.shift z)
  intro f
  have col : scalarValue (ShiftEnclosure.scalarWitness (shape s).rowShift.shift z).val f =
      CertificateScalars.value (shape s) v.val f :=
    ShiftEnclosure.scalarData_value (shape s).rowShift.shift (CertificateScalars.shiftTable (shape s) v.val) f
  rw [col, same]
  let u := (instanceWitness s w).val
  let r := InstanceData.Reduction.root s u
  have eq : ReductionScalars.baseShape s.base r = raw := root_aligned s w
  change CertificateScalars.value (shape s) raw f = f.valueOf
    (InstanceData.Reduction.decodedData s u reps (CertificateScalars.ambientData (shape s) raw D) count B)
    (InstanceData.Reduction.instanceData s u) (ReductionAdjoint.numbers s.base r N)
    (ReductionAdjoint.reduction s.base r B)
  rw [← eq] at twist ⊢
  exact columns s reps D count N B u twist f

end
end
end AlpogeBuckmaster.Translation.InstanceScalars
