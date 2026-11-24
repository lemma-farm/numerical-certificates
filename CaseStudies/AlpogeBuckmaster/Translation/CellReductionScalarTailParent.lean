import Translation.CellReductionScalarTail
import Translation.CellReductionJoinIff

namespace AlpogeBuckmaster.Translation.CellReduction.ScalarTail
open NumericalCertificates
open InstanceData.Reduction (Layout)
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] ReductionScalarsStiff.certificate ReductionDefectRowsPacked.nativeCertificate join

/-- Reuse the row and stiffness tests while projecting a larger passing
parent to its offset prefix. The underlying tensor and the three tested views
are preserved. -/
theorem rebaseAt (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
    (blocks : Blocks s P degree terms) (a : Certificate P T) (b : Certificate P U)
    (v : (certificate s input blocks a).witness)
    (pass : IncludedAt v.val b.premise b.conclusion) :
    IncludedAt v.val (certificate s input blocks b).premise (certificate s input blocks b).conclusion := by
  let rows := rowsWitness s input blocks a v
  let stiff := stiffWitness s input blocks a v
  refine (join_included_iff (identityView P) (scalarInput s input) (withRows s input blocks b)
    (ReductionScalarsStiff.certificate s.base) v.val).2 ⟨?_,stiff.property⟩
  exact (join_included_iff (identityView P) (rowsInput s input blocks) b (RowsCertificate s degree terms) v.val).2 ⟨pass,rows.property⟩

def rebase (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
    (blocks : Blocks s P degree terms) (a : Certificate P T) (b : Certificate P U)
    (v : (certificate s input blocks a).witness) (pass : IncludedAt v.val b.premise b.conclusion) :
    (certificate s input blocks b).witness := ⟨v.val, rebaseAt s input blocks a b v pass⟩

end
end AlpogeBuckmaster.Translation.CellReduction.ScalarTail
