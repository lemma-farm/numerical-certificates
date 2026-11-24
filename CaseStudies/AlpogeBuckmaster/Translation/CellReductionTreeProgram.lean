import Translation.CellReductionCreditStaticPlan
import Translation.TreeCandidateStaticCompiler
import Translation.CellReductionJoin

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates Breakdown.CertCell
open CellCalculusRecord (FiniteLayout project)
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 1200000

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} (p : TreeCandidate.Static.Plan l)
    (tree : TensorMap [P] [p.Data]) (credit : CellReductionCredit.StaticProgram l t g)
    (base : Certificate P tests)

/-- The fixed compiled tree and credit residuals read the same cell matrix,
credit patch and ownership indices as the proof of the earlier conditions. -/
def withTreeCredit :=
  credit.withParent (identityView P) (join (identityView P) (identityView P) base (p.certificate (identityView P) tree))

variable (w : (withTreeCredit p tree credit base).witness)

def beforeTreeCredit : base.witness :=
  let b := credit.baseWitness (identityView P) (join (identityView P) (identityView P) base (p.certificate (identityView P) tree)) w
  firstWitness (identityView P) (identityView P) base (p.certificate (identityView P) tree) b

theorem beforeTreeCredit_val : (beforeTreeCredit p tree credit base w).val = w.val := rfl

end
end AlpogeBuckmaster.Translation.CellReduction
