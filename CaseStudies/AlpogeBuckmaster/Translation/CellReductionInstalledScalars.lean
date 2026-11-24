import Translation.CellReductionInstalledTree
import Translation.CellReductionScalarChecks
import Translation.CellReductionJoinIff

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout
open NumericalCertificates
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources)
open private attachedTail from Translation.CellReductionScalarChecks
noncomputable section
set_option maxRecDepth 2000
set_option maxHeartbeats 1100000

variable {s : Layout n width c e m} {extra : ℕ} {l : Record s extra}
variable (blocks : ScalarTail.Blocks s (Data s extra) degree terms) (src : Sources s (Data s extra))
variable (z : CellLayout s extra l (scalarSources s extra blocks src))

/-- Extend the passing cell certificate with the stiff, defect-row, pairing
and scalar inclusion tests. The cell and offset tests are retained once. -/
def withScalars :=
  join (identityView (Data s extra)) (identityView (Data s extra))
    (ScalarTail.certificate s (instanceInput s extra) blocks z.certificate)
    (scalarInclusionCertificate s extra blocks z.source z.input.shells z.input.offset)

variable (w : (withScalars blocks src z).witness)

def cellPass : z.certificate.witness :=
  let idView := identityView (Data s extra)
  let tail := ScalarTail.certificate s (instanceInput s extra) blocks z.certificate
  let inclusion := scalarInclusionCertificate s extra blocks z.source z.input.shells z.input.offset
  ScalarTail.parentWitness s (instanceInput s extra) blocks z.certificate
    (firstWitness idView idView tail inclusion w)

theorem cellPass_val : (cellPass blocks src z w).val = w.val := rfl

attribute [local irreducible] ReductionScalarsStiff.certificate ReductionDefectRowsPacked.nativeCertificate join

/-- Reuse the row and stiffness tests while projecting a larger passing
parent to its offset prefix. The underlying tensor and the three tested views
are preserved. -/
private theorem offsetTailIncluded (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
    (blocks : ScalarTail.Blocks s P degree terms) (a : Certificate P T) (b : Certificate P U)
    (v : (ScalarTail.certificate s input blocks a).witness)
    (pass : IncludedAt v.val b.premise b.conclusion) :
    IncludedAt v.val (ScalarTail.certificate s input blocks b).premise (ScalarTail.certificate s input blocks b).conclusion := by
  let rows := ScalarTail.rowsWitness s input blocks a v
  let stiff := ScalarTail.stiffWitness s input blocks a v
  refine (join_included_iff (identityView P) (ScalarTail.scalarInput s input) (ScalarTail.withRows s input blocks b)
    (ReductionScalarsStiff.certificate s.base) v.val).2 ⟨?_,stiff.property⟩
  exact (join_included_iff (identityView P) (ScalarTail.rowsInput s input blocks) b (ScalarTail.RowsCertificate s degree terms) v.val).2 ⟨pass,rows.property⟩

attribute [local irreducible] ScalarTail.certificate withOffset CellLayout.certificate

private theorem rebaseWithInclusion (layout : Layout n width c e m)
    (input : TensorMap [P] [InstanceScalars.Data layout]) (b : ScalarTail.Blocks layout P degree terms)
    (parent : Certificate P T) (offset : Certificate P U) (inclusion : Certificate P V)
    (pass : (join (identityView P) (identityView P) (ScalarTail.certificate layout input b parent) inclusion).witness)
    (offsetPass : IncludedAt pass.val offset.premise offset.conclusion) :
    let checked := join (identityView P) (identityView P) (ScalarTail.certificate layout input b offset) inclusion
    IncludedAt pass.val checked.premise checked.conclusion := by
  let idView := identityView P
  let tail := ScalarTail.certificate layout input b parent
  obtain ⟨tailPass, inclusionPass⟩ := (join_included_iff idView idView tail inclusion pass.val).1 pass.property
  have h := offsetTailIncluded layout input b parent offset ⟨pass.val, tailPass⟩ offsetPass
  exact (join_included_iff idView idView (ScalarTail.certificate layout input b offset) inclusion pass.val).2
    ⟨h, inclusionPass⟩

def scalarPass :
    (withScalarChecks s extra blocks z.programs z.input.reps z.secants z.source z.input.shells z.input.offset).witness := by
  let offset := withOffset s extra z.programs z.input.reps z.secants z.source z.input.shells z.input.offset
  let parent := cellPass blocks src z w
  let base := z.offsetPass parent
  have value : base.val = w.val := (z.offsetPass_val parent).trans (cellPass_val blocks src z w)
  have checked := Eq.mp (congrArg (fun t => IncludedAt t offset.premise offset.conclusion) value) base.property
  unfold withScalarChecks attachedTail
  exact ⟨w.val, rebaseWithInclusion s (instanceInput s extra) blocks z.certificate offset
    (scalarInclusionCertificate s extra blocks z.source z.input.shells z.input.offset) w checked⟩

theorem scalarPass_val : (scalarPass blocks src z w).val = w.val := rfl

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
