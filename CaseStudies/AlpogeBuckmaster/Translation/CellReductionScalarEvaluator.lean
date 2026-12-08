import Translation.CellReductionScalarSound
import Translation.CellReductionScalarPhysical

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation MeasureTheory
open InstanceData.Reduction (Layout parameters)
open InstanceData.Reduction.Native (Sources)
noncomputable section
set_option hygiene false
set_option maxHeartbeats 650000
attribute [local irreducible] withScalarChecks withOffset withEnclosure
  InstanceScalars.certificate InstanceData.Reduction.certificate ReductionAdjoint.certificate
  LinkedPotentials.certificate RowFamily.certificate CellMesh.certificate

section
variable {n width c e m degree terms : ℕ}
variable (s : Layout n width c e m) (extra : ℕ)
local notation "P" => Data s extra
variable (blocks : ScalarTail.Blocks s P degree terms)
  (a : Programs P n (parameters s)) (reps : Finset (ℤ × ℤ)) (secants : SecantTable s.weights.bounds.labels)
  (src : Sources s P) (shells : ℕ) (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
  (w : (withScalarChecks s extra blocks a reps secants src shells offset).witness)

local notation "source" => scalarSources s extra blocks src
local notation "B" => InstanceData.Reduction.Native.entries s source shells offset w.val
local notation "native" => InstanceData.Reduction.Native.decodePacked s source shells offset w.val reps


/-- The scalar defect evaluator uses the actual offset witness retained by the
shared cell parent. -/
theorem scalarDefectProgram_ae
    (agree : OffsetEnclosure.Agrees) (symmetries : OffsetEnclosure.ProfileSymmetries)
    (inst : InstantiationBounded native (B).profile (B).pressure (B).adjointFields)
    (q : Fin (parameters s) → ℝ) (t : ℝ) :
    ∀ᵐ y : Space ∂volume,
      OffsetEnclosure.defectAt s.base.base.base
        (ReductionAdjoint.reductionData s.base (InstanceData.Reduction.root s ((source).data w.val)))
        (OffsetEnclosure.defectProgram s.base.base.base) q t y = (native).cert.defect q t y := by
  let parent := offsetOfScalarChecks s extra blocks a reps secants src shells offset w
  exact InstanceData.Reduction.Native.defectProgram_ae_of_offset s source shells offset w.val reps
    (offsetOfEnclosure s extra a reps secants src shells offset parent)
    (offsetData_eq s extra a reps secants src shells offset parent) agree symmetries inst q t

theorem certificateClauses_of_scalarAndOffsetChecks
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : OffsetEnclosure.Agrees) (symmetries : OffsetEnclosure.ProfileSymmetries)
    (F : GivenShapeEntry (parameters s)) (N : CoerciveNumbers)
    (domain : CertificateScalars.DomainFrame (native).cert)
    (inst : InstantiationBounded native (B).profile (B).pressure (B).adjointFields) :
    CertificateClauses (native).cert :=
  certificateClauses_of_scalarChecks s extra blocks a reps secants src shells offset w
    regularity agree F N domain (fun q _ t _ => scalarDefectProgram_ae s extra blocks a reps secants src shells offset w
      agree symmetries inst q t)

end

end
end AlpogeBuckmaster.Translation.CellReduction
