import Certificate.CellBoxReplay
import Certificate.CellLeafProgram
import Certificate.CellLeafScalarProgram

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates RealNode

/-- The four cell tests use one wall row and one charge program for each resolved mode. -/
structure CandidateSources (s : Layout P n) (k : ℕ) where
  walls : Fin n → TensorMap [P] [Vec 4]
  hessian : ∀ K, (s.mesh.cells K).resolved → TensorMap (CellLeafProgram.CoeffQuery P k) [Vec 2]
  lower : ∀ K, (s.mesh.cells K).resolved → TensorMap (CellLeafProgram.CoeffQuery P k) [Vec 3]
  charges : ∀ K, (s.mesh.cells K).resolved → TensorMap (CellLeafProgram.ChargeQuery P) [Vec 4]

def staticCheck (s : Layout P n) (k : ℕ) (K : Fin n) (i : (s.mesh.cells K).resolved) :
    Region P (CellLeafProgram.Tests k) :=
  let args : TensorMap (CellLeafProgram.Args P k) [P,R0] :=
    tensorMap [w,_q,_u,_v,ε,_S,_V] => yieldTensors [w,ε]
  ⟨[[],[],[12,12,(s.field K i).dr+1,(s.field K i).dz+1]], args.pipeMaps (scalarStaticProgram s K i)⟩

def scalarCheck (s : Layout P n) (source : CandidateSources s k) (K : Fin n)
    (i : (s.mesh.cells K).resolved) : Region P (CellLeafProgram.Tests k) :=
  let args : TensorMap (CellLeafProgram.Args P k) (MarginInputs P k) :=
    tensorMap [w,q,u,v,ε,_S,_V] => yieldTensors [w,q,u,v,ε]
  ⟨[[],[],[],[],[]],
    args.pipeMaps (scalarProgram s K i (source.walls K) (source.hessian K i) (source.charges K i))⟩

def modeCheck (s : Layout P n) (domain : Region P [Vec k]) (source : CandidateSources s k)
    (K : Fin n) (i : (s.mesh.cells K).resolved) : Region P (CellLeafProgram.Tests k) :=
  (staticCheck s k K i).inter ((scalarCheck s source K i).inter
    ((CellLeafProgram.matrixCertificate s K i (source.walls K) domain (source.lower K i)).conclusion.inter
      (CellLeafProgram.pointwiseCertificate s K i (source.walls K) domain (source.charges K i)).conclusion))

def candidateChecks (s : Layout P n) (domain : Region P [Vec k]) (source : CandidateSources s k) :
    List (Region P (CellLeafProgram.Tests k)) :=
  (List.finRange n).flatMap fun K =>
    (CellBoxReplay.labelList (s.mesh.cells K).resolved).map (modeCheck s domain source K)

/-- Check each resolved mode on its cell using a common parameter domain and positive slack. -/
def certificate (s : Layout P n) (domain : Region P [Vec k]) (source : CandidateSources s k) :
    Certificate P (CellLeafProgram.Tests k) where
  premise := CellLeafProgram.premise domain
  conclusion := (candidateChecks s domain source).foldr Region.inter ⟨[],.ret .nil⟩

end AlpogeBuckmaster.Translation.CellLeaf
