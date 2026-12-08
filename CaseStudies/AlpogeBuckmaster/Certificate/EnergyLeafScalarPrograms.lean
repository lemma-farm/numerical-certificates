import Certificate.ComplexNode
import Certificate.CellPolynomials

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode CellPolynomials

abbrev RealMap (P : TensorTy) := TensorMap [P] [R0]
abbrev ComplexMap (P : TensorTy) := TensorMap [P] [C0]

def realLiteral (z : ℤ) : RealMap P :=
  tensorMap [_w] =>
    letTensor value : R0 := ∑ᵀ over [] => Expr.toReal (.integer z);
    yieldTensors [value]

def realAdd (a b : RealMap P) : RealMap P :=
  (a.pairMaps b).pipeMaps
    (tensorMap [x,y] =>
      letTensor v : R0 := ∑ᵀ over [x,y] => x+y;
      yieldTensors [v])

def realSub (a b : RealMap P) : RealMap P :=
  (a.pairMaps b).pipeMaps
    (tensorMap [x,y] =>
      letTensor v : R0 := ∑ᵀ over [x,y] => x-y;
      yieldTensors [v])

def realMul (a b : RealMap P) : RealMap P :=
  (a.pairMaps b).pipeMaps
    (tensorMap [x,y] =>
      letTensor v : R0 := ∑ᵀ over [x,y] => x*y;
      yieldTensors [v])

def realDiv (a b : RealMap P) : RealMap P :=
  (a.pairMaps b).pipeMaps
    (tensorMap [x,y] =>
      letTensor v : R0 := ∑ᵀ over [x,y] => x/y;
      yieldTensors [v])

def realNeg (a : RealMap P) : RealMap P :=
  a.pipeMaps
    (tensorMap [x] =>
      letTensor v : R0 := ∑ᵀ over [x] => -x;
      yieldTensors [v])

def realPow (a : RealMap P) (n : ℕ) : RealMap P :=
  a.pipeMaps
    (tensorMap [x] =>
      letTensor v : R0 := ∑ᵀ over [x] => x ^ n;
      yieldTensors [v])

def realZeroFlag (a : RealMap P) : RealMap P :=
  a.pipeMaps
    (tensorMap [x] =>
      letTensor v : R0 := ∑ᵀ over [x] => 1-x/x;
      yieldTensors [v])

def complexLiteral (re im : ℤ) : ComplexMap P :=
  tensorMap [_w] =>
    letTensor v : C0 := ∑ᵀ over [] => Expr.pair (Expr.toReal (.integer re)) (Expr.toReal (.integer im));
    yieldTensors [v]

def complexAdd (a b : ComplexMap P) : ComplexMap P :=
  (a.pairMaps b).pipeMaps
    (tensorMap [x,y] =>
      letTensor v : C0 := ∑ᵀ over [x,y] => x+y;
      yieldTensors [v])

def complexSub (a b : ComplexMap P) : ComplexMap P :=
  (a.pairMaps b).pipeMaps
    (tensorMap [x,y] =>
      letTensor v : C0 := ∑ᵀ over [x,y] => x-y;
      yieldTensors [v])

def complexMul (a b : ComplexMap P) : ComplexMap P :=
  (a.pairMaps b).pipeMaps
    (tensorMap [x,y] =>
      letTensor v : C0 := ∑ᵀ over [x,y] => x*y;
      yieldTensors [v])

def complexConj (a : ComplexMap P) : ComplexMap P :=
  a.pipeMaps
    (tensorMap [x] =>
      letTensor v : C0 := ∑ᵀ over [x] => Expr.pair x.re (-x.im);
      yieldTensors [v])

def realToComplex (a : RealMap P) : ComplexMap P :=
  a.pipeMaps
    (tensorMap [x] =>
      letTensor v : C0 := ∑ᵀ over [x] => Expr.toComplex x;
      yieldTensors [v])

def realSum (xs : List (RealMap P)) : RealMap P := xs.foldr realAdd (realLiteral 0)
def complexSum (xs : List (ComplexMap P)) : ComplexMap P := xs.foldr complexAdd (complexLiteral 0 0)

def realEntry (i : Fin n) (j : Fin m) : RealMap (Mat n m) :=
  tensorMap [a] =>
    letTensor v : R0 := ∑ᵀ over [a[x,y] as v] => δ[x,.integer i.val]*δ[y,.integer j.val]*v;
    yieldTensors [v]

end AlpogeBuckmaster.Translation.EnergyLeaf
