import Translation.InstantiationCandidateData
import Translation.PressureShape

namespace AlpogeBuckmaster.Translation.InstantiationCandidate
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem
noncomputable section

def decodePressure (s : Layout n) (w : Tensor (Data s)) :=
  PressureShape.decode s.pressure (pressureData s w)

def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.base.base.rowShift.shift.chart.parameters) :=
  dataWithPressure s w reps D count F (decodePressure s w)

/-- A single candidate supplies the velocity, pressure and adjoint families
for the paper's instantiation, together with its shift and coercivity bounds. -/
theorem instantiationCandidate_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.base.base.rowShift.shift.chart.parameters) (N : CoerciveNumbers) :
    Facts s w.val (decodedData s w.val reps D count F) F N (decodePressure s w.val) := by
  let v : (PressureShape.certificate s.pressure).witness :=
    ⟨pressureData s w.val, (pressureWitness s w).property⟩
  have h := PressureShape.isPressureShapeEntry_of_witness s.pressure v D (profile s w.val)
  exact facts_of_pressure_fields regularity agree s w reps D count F N (decodePressure s w.val)
    h.centre_valid h.tangent_valid

end
end AlpogeBuckmaster.Translation.InstantiationCandidate
