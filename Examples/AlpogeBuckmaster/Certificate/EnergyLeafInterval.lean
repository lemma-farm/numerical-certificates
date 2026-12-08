import Certificate.EnergyLeafMomentMaps
import Certificate.ModeCoverPieceReplay

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode

private def intervalSqrt (a : RealMap P) : RealMap P :=
  a.pipeMaps (tensorMap [x] =>
    letTensor v : R0 := ∑ᵀ over [x] => Expr.sqrt x;
    yieldTensors [v])

private def intervalCoeff (a : MomentPolynomial P) (i : ℕ) : RealMap P :=
  realSum (a.map fun t => if t.1 = i then t.2 else realLiteral 0)

private def intervalScale (s : RealMap P) (a : MomentPolynomial P) : MomentPolynomial P :=
  a.map fun t => (t.1,realMul s t.2)

private def intervalRemainder (lo hi : RealMap P) (n : ℕ)
    (p : Fin n → MomentPolynomial P) : MomentPolynomial P :=
  let m := MomentPolynomial.monic (P := P) n
  m ++ (List.finRange n).flatMap fun i =>
    (intervalScale ((m.mul (p i)).moment lo hi) (p i)).neg

/-- Compute the unit-weight Gram–Schmidt polynomial in physical monomials. -/
def intervalPolynomial (lo hi : RealMap P) : (n : ℕ) → MomentPolynomial P
  | n =>
    let q := intervalRemainder lo hi n (fun i => intervalPolynomial lo hi i.val)
    let scale := realDiv (realLiteral 1) (intervalSqrt ((q.mul q).moment lo hi))
    (List.finRange (n+1)).map fun i => (i.val,realMul scale (intervalCoeff q i.val))
termination_by n => n

/-- The canonical face test reads only its two wall coordinates. -/
def intervalTest (lo hi : RealMap P) (n : ℕ) : TensorMap [P] [Vec (n+1)] :=
  ModeCoverPieceReplay.amplitudeVector (fun i : Fin (n+1) =>
    intervalCoeff (intervalPolynomial lo hi n) i.val)

end AlpogeBuckmaster.Translation.EnergyLeaf
