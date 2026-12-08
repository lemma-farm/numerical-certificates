import Certificate.TreeCandidateProgramTools
import Certificate.TreeLeaves

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode SignedTree

structure TopologyPrograms (P : TensorTy) (nodes leaves columns a b : ℕ) where
  parent : Values P (Flags nodes)
  leafOwner : Values P (Flags leaves)
  columnOwner : Values P (Flags columns)
  partner : Values P (Flags leaves)
  pivot : Values P ⟨.int,[nodes,a+b]⟩
  slack : Values P (Mat nodes (a+b))
  front : Values P (Forms nodes (a+b))

def TopologyPrograms.topologyCheck (p : TopologyPrograms P nodes leaves columns a b)
    (root : Fin nodes) : Region P (Tests (a+b)) :=
  fromKernel (ss := [[nodes],[leaves],[columns]])
    (static (collect (.cons p.parent (.cons p.leafOwner (.cons p.columnOwner .nil)))))
    (topology nodes leaves columns root)

def TopologyPrograms.pieceCheck (p : TopologyPrograms P nodes leaves columns a b) :
    Region P (Tests (a+b)) :=
  fromKernel (ss := [[leaves]]) (static (collect (.cons p.leafOwner (.cons p.partner .nil))))
    (matchLeafOwners leaves)

def TopologyPrograms.pivotCheck (p : TopologyPrograms P nodes leaves columns a b)
    (root : Fin nodes) : Region P (Tests (a+b)) :=
  let data := static (collect (.cons p.pivot (.cons p.slack (.cons p.front .nil))))
  fromKernel (ss := [[a+b],[nodes,a+b],[],[]]) (data.pairMaps (vector.pairMaps Program.slack))
    (pivotCount nodes a b columns root)

def TopologyPrograms.regions (p : TopologyPrograms P nodes leaves columns a b) (root : Fin nodes) :
    List (Region P (Tests (a+b))) :=
  [p.topologyCheck root, p.pieceCheck, p.pivotCheck root]

end AlpogeBuckmaster.Translation.TreeCandidate.Program
