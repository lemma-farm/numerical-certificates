import Certificate.CellPolynomials
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode CellPolynomials

/-- Gather a single complex coefficient from its existing two monomial axes. -/
def rowCoefficient (i : Fin m) (j : Fin n) : TensorMap [CMat m n] [C0] :=
  tensorMap [a] =>
    letTensor entry : C0 := ∑ᵀ over [a[u,v]] => δ[u, .integer i.val] * δ[v, .integer j.val] * a;
    yieldTensors [entry]

def rowComplexPair : TensorMap [R0, R0] [C0] :=
  tensorMap [r,i] =>
    letTensor z : C0 := ∑ᵀ over [r,i] => Expr.pair r i;
    yieldTensors [z]

def rowComplexComponent (imaginary : Bool) : TensorMap [C0] [R0] :=
  tensorMap [z] =>
    letTensor v : R0 := ∑ᵀ over [z] => if imaginary then z.im else z.re;
    yieldTensors [v]

def rowConjugate : TensorMap [C0] [C0] :=
  tensorMap [z] =>
    letTensor c : C0 := ∑ᵀ over [z] => Expr.pair z.re (-z.im);
    yieldTensors [c]

def rowComplexBinary (product : Bool) : TensorMap [C0, C0] [C0] :=
  tensorMap [x,y] =>
    letTensor z : C0 := ∑ᵀ over [x,y] => if product then x*y else x+y;
    yieldTensors [z]

end AlpogeBuckmaster.Translation.AssemblyRows
