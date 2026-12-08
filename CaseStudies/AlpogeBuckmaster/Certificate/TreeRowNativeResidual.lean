import Certificate.TreeCandidateProgramTools
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program

def rowResidual (slaved : ℕ) : TensorMap [CMat 1 slaved, CMat 1 slaved, R0] [Mat 1 slaved] :=
  tensorMap [actual, expected, ε] =>
    letTensor residual : Mat 1 slaved := ∑ᵀ (i,j) over [actual[i,j] as a, expected[i,j] as b, ε] =>
      let z := a - b;
      ε - (z.re * z.re + z.im * z.im);
    yieldTensors [residual]

def compareRow (actual expected : Values P (CMat 1 slaved)) : Region P (Tests width) :=
  fromKernel (ss := [[1,slaved]]) ((static (actual.pairMaps expected)).pairMaps slack) (rowResidual slaved)

def partRow (P : TensorTy) (slaved : ℕ) (conj : Bool) (re im : Option (Fin slaved)) (scale : ℤ := 1) :
    Values P (CMat 1 slaved) :=
  let r : ℤ := (re.map fun i => (i.val : ℤ)).getD (-1)
  let m : ℤ := (im.map fun i => (i.val : ℤ)).getD (-1)
  tensorMap [_w] =>
    letTensor parts : CMat 1 slaved := ∑ᵀ (i,j) over [] =>
      Expr.toComplex (Expr.toReal (.integer scale)) *
        Expr.pair (δ[j, .integer r]) (Expr.toReal (.integer (if conj then -1 else 1)) * δ[j, .integer m]);
    yieldTensors [parts]

def singletonRow (width : ℕ) : TensorMap [CMat 1 width] [CVec width] :=
  tensorMap [row] =>
    letTensor vector : CVec width := ∑ᵀ (j) over [row[i,j] as z] => z;
    yieldTensors [vector]

end AlpogeBuckmaster.Translation.TreeRowNative
