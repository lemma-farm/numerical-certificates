import Certificate.TreeCandidateTopologyProgram
import Translation.TreeCandidateProgramTools
import Auxiliary.TreePivot

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode SignedTree
open TensorMap (pairMaps_eval)
noncomputable section

theorem TopologyPrograms.topology_of_pass (p : TopologyPrograms P nodes leaves columns a b)
    (root : Fin nodes) (w : Tensor P) (x : Fin (a+b) → ℝ) (ε : ℝ)
    (h : (p.topologyCheck root).Mem w (tests x ε)) :
    allPositive [[nodes],[leaves],[columns]] ((topology nodes leaves columns root).eval
      (.cons (read p.parent w) (.cons (read p.leafOwner w) (.cons (read p.columnOwner w) .nil)))) := by
  unfold TopologyPrograms.topologyCheck at h
  rw [kernel_mem,static_eval] at h
  simpa only [collect_cons_eval,collect_nil_eval] using h

theorem TopologyPrograms.piece_of_pass (p : TopologyPrograms P nodes leaves columns a b)
    (w : Tensor P) (x : Fin (a+b) → ℝ) (ε : ℝ) (h : p.pieceCheck.Mem w (tests x ε)) :
    allPositive [[leaves]] ((matchLeafOwners leaves).eval (.cons (read p.leafOwner w) (.cons (read p.partner w) .nil))) := by
  unfold TopologyPrograms.pieceCheck at h
  rw [kernel_mem,static_eval] at h
  simpa only [collect_cons_eval,collect_nil_eval] using h

theorem TopologyPrograms.pivot_of_pass (p : TopologyPrograms P nodes leaves columns a b)
    (root : Fin nodes) (w : Tensor P) (x : Fin (a+b) → ℝ) (ε : ℝ)
    (h : (p.pivotCheck root).Mem w (tests x ε)) :
    allPositive [[a+b],[nodes,a+b],[],[]] ((pivotCount nodes a b columns root).eval
      (pivotArgs (read p.pivot w) (read p.slack w) (read p.front w) x ε)) := by
  unfold TopologyPrograms.pivotCheck at h
  rw [kernel_mem,pairMaps_eval,static_eval] at h
  simp only [collect_cons_eval,collect_nil_eval,pairMaps_eval,vector_eval,slack_eval,Tuple.append] at h
  exact h

end
end AlpogeBuckmaster.Translation.TreeCandidate.Program
