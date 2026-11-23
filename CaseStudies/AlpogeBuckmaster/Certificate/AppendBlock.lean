import Certificate.RowFamily
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.AppendBlock
open NumericalCertificates RealNode ComplexNode
open private liftRefs inputRefs from NumericalCertificates.DSL

/-- Append a real coefficient block to a complex vector. The first component
retains all its tests. The appended block is tested at the same scalar slack. -/
abbrev Data (a b : ℕ) := CVec (a+b)

def prefixMap (a b : ℕ) : TensorMap [Data a b] [CVec a] :=
  tensorMap [w] =>
    letTensor v : CVec a := RowFamily.takePrefix w;
    yieldTensors [v]

def suffixMap (a b : ℕ) : TensorMap [Data a b] [Vec b] :=
  tensorMap [w] =>
    letTensor v : Vec b := ∑ᵀ (i) over [w[j] as z] => δ[j,.integer a+i] * z.re;
    yieldTensors [v]

private def dataMap (m : TensorMap [P] [Q]) (tests : List TensorTy) :
    TensorMap (P :: tests) [Q] :=
  (TensorMap.ret (.cons .here .nil)).pipeMaps m

def baseArgs (a b : ℕ) (ts : List TensorTy) :
    TensorMap (Data a b :: ts) (CVec a :: ts) :=
  (dataMap (prefixMap a b) ts).pairMaps (.ret (liftRefs _ (inputRefs ts)))

def blockArgs (a b : ℕ) (ts : List TensorTy) :
    TensorMap (Data a b :: R0 :: ts) [Vec b,R0] :=
  (dataMap (suffixMap a b) (R0 :: ts)).pairMaps (.ret (.cons (.next .here) .nil))

private def pull (args : TensorMap (P :: T) (Q :: S)) (r : Region Q S) : Region P T :=
  ⟨r.shapes,args.pipeMaps r.residuals⟩

def certificate (base : Certificate (CVec a) (R0 :: ts)) (block : Certificate (Vec b) [R0]) :
    Certificate (Data a b) (R0 :: ts) where
  premise := pull (baseArgs a b _) base.premise
  conclusion := (pull (baseArgs a b _) base.conclusion).inter (pull (blockArgs a b ts) block.conclusion)

end AlpogeBuckmaster.Translation.AppendBlock
