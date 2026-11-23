import Certificate.TreeCandidateRealProgram
import Translation.TreeCandidateProgramTools
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode
open TensorMap (pairMaps_eval)
noncomputable section

def RealPrograms.decode (p : RealPrograms P width pos cols) (w : Tensor P) : NodeTables width pos cols where
  input := read p.input w
  base := read p.base w
  assembled := read p.assembled w
  front := read p.front w
  E := read p.E w
  F := read p.F w
  pivots := read p.pivots w
  pivotValue := read p.pivotValue w
  weight := read p.weight w
  radius := read p.radius w
  treeSlack := read p.treeSlack w
  plusCols := read p.plusCols w
  minusCols := read p.minusCols w

private theorem RealPrograms.args_eval (p : RealPrograms P width pos cols) (w : Tensor P)
    (x : Fin width → ℝ) (ε : ℝ) :
    p.argsMap.eval (.cons w (tests x ε)) = (p.decode w).args x ε := by
  simp only [RealPrograms.argsMap, pairMaps_eval, static_eval, collect_cons_eval,
    collect_nil_eval, vector_eval, slack_eval, Tuple.append]
  rfl

attribute [local irreducible] RealNode.residuals

theorem RealPrograms.checks_of_pass (p : RealPrograms P width pos cols) (w : Tensor P)
    (pass : ∀ x ε, 0 < ε → p.region.Mem w (tests x ε)) :
    RealNode.Checks (p.decode w) := by
  intro x ε he
  have h := (kernel_mem (ss := RealShapes width) p.argsMap (residuals width pos cols)
    w (tests x ε)).mp (pass x ε he)
  rw [p.args_eval] at h
  exact h

end
end AlpogeBuckmaster.Translation.TreeCandidate.Program
