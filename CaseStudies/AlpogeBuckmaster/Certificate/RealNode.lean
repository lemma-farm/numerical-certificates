import Certificate.Scalars

namespace AlpogeBuckmaster.Translation.RealNode
open NumericalCertificates

abbrev Vec (n : Nat) : TensorTy := ⟨.real, [n]⟩
abbrev Mat (m n : Nat) : TensorTy := ⟨.real, [m,n]⟩
abbrev Flags (n : Nat) : TensorTy := ⟨.int, [n]⟩

private def absR (x : Expr V .real) : Expr V .real := Expr.sqrt (x ^ 2)

private def symmetry (A : Slot Γ (Mat n n)) (ε : Slot Γ R0) : Step Γ (Mat n n) :=
  ∑ᵀ (i,j) over [A[i,j] as a, A[j,i] as b, ε[] as e] => e - absR (a - b)

private def nonnegative (A : Slot Γ (Mat n n)) (ε : Slot Γ R0) : Step Γ (Mat n n) :=
  ∑ᵀ (i,j) over [A[i,j] as a, ε[] as e] => e + a

set_option maxRecDepth 8192 in
/-- Residuals for the eleven fields of PassesRealNodeEnclosure, for a fixed node.
The last two arguments are universally varied: the real test vector and positive slack.
The caller supplies the tree's assembled input, front and node-selected negative columns.
A nonzero integer flags a pivot. -/
def residuals (n pos neg : Nat) :
    TensorMap [Mat n n, Mat n n, Mat n n, Mat n n, Mat n n, Mat n n,
      Flags n, Vec n, Vec n, Vec n, Vec n, Mat n pos, Mat n neg, Vec n, R0]
      [R0, Mat n n, Mat n n, Vec n, Mat n n, Mat n n, Mat n n, Mat n n,
        Vec n, R0, Vec n] :=
  tensorMap [input, base, assembled, front, E, F, pivots, pivotValue,
      weight, radius, treeSlack, plusCols, minusCols, x, ε] =>
    letTensor plusGram : Mat n n :=
      ∑ᵀ (i,j) over [plusCols[i,c] as a, plusCols[j,c] as b] => a * b;
    letTensor minusGram : Mat n n :=
      ∑ᵀ (i,j) over [minusCols[i,c] as a, minusCols[j,c] as b] => a * b;
    letTensor remainder : Mat n n :=
      ∑ᵀ (i,j) over [input[i,j] as m, base[i,j] as b, pivots[i] as p,
        pivotValue[i] as v, plusGram[i,j] as g, minusGram[i,j] as h] =>
        m - kronecker i j * (1 - Expr.toReal (Expr.delta p)) * v - g + h - b;
    letTensor rowCost : Vec n :=
      ∑ᵀ (i) over [remainder[i,j] as r, E[i,j] as e, F[i,j] as f, weight[j] as w] =>
        (absR r + e + f) / w;
    letTensor rowBound : Vec n :=
      ∑ᵀ (i) over [weight[i] as w, rowCost[i] as c, radius[i] as r, ε[] as e] =>
        e + (r - w * c);
    letTensor lowerDifference : R0 :=
      ∑ᵀ () over [x[i] as u, x[j] as v, assembled[i,j] as t, input[i,j] as m, E[i,j] as e] =>
        u * (t - m) * v + absR u * e * absR v;
    letTensor inputLower : R0 :=
      ∑ᵀ () over [lowerDifference[] as d, ε[] as e] => e + d;
    letTensor upperDifference : R0 :=
      ∑ᵀ () over [x[i] as u, x[j] as v, base[i,j] as b, front[i,j] as t,
        pivots[i] as p, radius[i] as r, F[i,j] as f] =>
        u * (b - kronecker i j * Expr.toReal (Expr.delta p) * r - t) * v + absR u * f * absR v;
    letTensor frontUpper : R0 :=
      ∑ᵀ () over [upperDifference[] as d, ε[] as e] => e + d;
    letTensor slackLe : Vec n :=
      ∑ᵀ (i) over [treeSlack[i] as s, pivotValue[i] as v, radius[i] as r,
        pivots[i] as p, ε[] as e] => e + (1 - Expr.toReal (Expr.delta p)) * (v - r - s);
    letTensor inputSymm : Mat n n := symmetry input ε;
    letTensor baseSymm : Mat n n := symmetry base ε;
    letTensor eNonneg : Mat n n := nonnegative E ε;
    letTensor eSymm : Mat n n := symmetry E ε;
    letTensor fNonneg : Mat n n := nonnegative F ε;
    letTensor fSymm : Mat n n := symmetry F ε;
    yieldTensors [inputLower, inputSymm, baseSymm, weight, eNonneg, eSymm,
      fNonneg, fSymm, rowBound, frontUpper, slackLe]

end AlpogeBuckmaster.Translation.RealNode
