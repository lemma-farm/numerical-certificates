import Translation.RealNode

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode

abbrev CMat (m n : Nat) : TensorTy := ⟨.complex, [m,n]⟩
abbrev CVec (n : Nat) : TensorTy := ⟨.complex, [n]⟩

private def conj (z : Expr V .complex) := Expr.pair z.re (-z.im)
private def modulus (z : Expr V .complex) := Expr.sqrt (z.re ^ 2 + z.im ^ 2)

private def hermitian (A : Slot Γ (CMat n n)) (ε : Slot Γ R0) : Step Γ (Mat n n) :=
  ∑ᵀ (i,j) over [A[i,j] as z, A[j,i] as y, ε[] as e] => e - modulus (z - conj y)

/-- Realification matrix from optional zero-based coordinates (none is -1). -/
def coordinates (n width : Nat) :
    TensorMap [Flags n, Flags n, Vec n] [CMat n width] :=
  tensorMap [realIndex, imagIndex, sign] =>
    letTensor matrix : CMat n width :=
      ∑ᵀ (j,k) over [realIndex[j] as r, imagIndex[j] as i, sign[j] as s] =>
        Expr.pair (kronecker r k) (s * kronecker i k);
    yieldTensors [matrix]

/-- Re and Im copies of the projected negative columns, before matching their
owners and injective placement in the signed tree. -/
def realColumns (n width neg : Nat) :
    TensorMap [CMat n width, CMat n neg, R0] [Mat width neg, Mat width neg] :=
  tensorMap [coords, columns, factor] =>
    letTensor product : CMat width neg :=
      ∑ᵀ (k,c) over [coords[j,k] as z, columns[j,c] as f] => conj z * f;
    letTensor realPart : Mat width neg :=
      ∑ᵀ (k,c) over [product[k,c] as z, factor[] as t] => Expr.sqrt t * z.re;
    letTensor imagPart : Mat width neg :=
      ∑ᵀ (k,c) over [product[k,c] as z, factor[] as t] => Expr.sqrt t * z.im;
    yieldTensors [realPart, imagPart]

/-- Weighted row enclosure and self-adjointness checks. Both Gram products are
formed explicitly, including the empty-column cases. -/
def rows (n pos neg : Nat) :
    TensorMap [CMat n n, CMat n n, Flags n, Vec n, CMat n pos, CMat n neg,
      Mat n n, Mat n n, Vec n, Vec n, R0] [Vec n, Mat n n, Mat n n, Vec n] :=
  tensorMap [input, base, pivots, value, plus, minus, E, F, weight, radius, ε] =>
    letTensor positiveGram : CMat n n :=
      ∑ᵀ (i,j) over [plus[i,c] as u, plus[j,c] as v] => u * conj v;
    letTensor negativeGram : CMat n n :=
      ∑ᵀ (i,j) over [minus[i,c] as u, minus[j,c] as v] => u * conj v;
    letTensor remainder : CMat n n :=
      ∑ᵀ (i,j) over [input[i,j] as m, pivots[i] as p, value[i] as v,
        positiveGram[i,j] as g, negativeGram[i,j] as h, base[i,j] as b] =>
          m - Expr.toComplex (kronecker i j * (1 - Expr.toReal (Expr.delta p)) * v) - g + h - b;
    letTensor costs : Vec n :=
      ∑ᵀ (i) over [remainder[i,j] as r, E[i,j] as e, F[i,j] as f, weight[j] as w] =>
        (modulus r + e + f) / w;
    letTensor rowBound : Vec n :=
      ∑ᵀ (i) over [weight[i] as w, radius[i] as r, costs[i] as c, ε[] as e] =>
        (r - w * c) + e;
    letTensor inputHermitian : Mat n n := hermitian input ε;
    letTensor baseHermitian : Mat n n := hermitian base ε;
    yieldTensors [weight, inputHermitian, baseHermitian, rowBound]

/-- Compare both enclosed forms on the same arbitrary real vector. The complex
test vector is obtained by applying the realification matrix to that vector. -/
def forms (n width : Nat) :
    TensorMap [CMat n width, CMat n n, CMat n n, Flags n, Vec n, Mat n n, Mat n n,
      Mat width width, Mat width width, R0, Vec width, R0] [R0,R0,R0] :=
  tensorMap [coords, input, base, pivot, radius, E, F, assembled, front, factor, x, ε] =>
    letTensor y : CVec n :=
      ∑ᵀ (i) over [coords[i,k] as z, x[k] as u] => z * Expr.toComplex u;
    letTensor inputTerm : R0 :=
      ∑ᵀ () over [y[i] as u, y[j] as v, input[i,j] as m, E[i,j] as e] =>
        modulus u * e * modulus v - (conj u * m * v).re;
    letTensor frontTerm : R0 :=
      ∑ᵀ () over [y[i] as u, y[j] as v, base[i,j] as m, F[i,j] as f,
        pivot[i] as p, radius[i] as r] =>
        (conj u * (m - Expr.toComplex (kronecker i j * Expr.toReal (Expr.delta p) * r)) * v).re
          + modulus u * f * modulus v;
    letTensor treeInput : R0 :=
      ∑ᵀ () over [x[i] as u, assembled[i,j] as m, x[j] as v] => u * m * v;
    letTensor treeFront : R0 :=
      ∑ᵀ () over [x[i] as u, front[i,j] as m, x[j] as v] => u * m * v;
    letTensor lower : R0 :=
      ∑ᵀ () over [treeInput[] as a, inputTerm[] as b, factor[] as t, ε[] as e] => a + t*b + e;
    letTensor upper : R0 :=
      ∑ᵀ () over [treeFront[] as a, frontTerm[] as b, factor[] as t, ε[] as e] => t*b - a + e;
    letTensor factorNonneg : R0 := ∑ᵀ () over [factor[] as t, ε[] as e] => t + e;
    yieldTensors [lower, upper, factorNonneg]

/-- Compare pivot sets, real/imaginary coordinate choices and transported slack.
Both optional index fields use -1 for none and valid coordinates otherwise. -/
def pivotTransport (n width : Nat) :
    TensorMap [Flags n, Flags n, Vec n, Flags n, Vec n, Vec n, Flags width, Vec width, R0, R0]
      [Vec n, Vec n, Vec width, Vec width] :=
  tensorMap [realIndex, imagIndex, imagSign, pivot, value, radius, treePivot, treeSlack, factor, ε] =>
    letTensor signEq : Vec n :=
      ∑ᵀ (j) over [pivot[j] as p, imagSign[j] as s, ε[] as e] =>
        e - (1 - Expr.toReal (Expr.delta p)) * Expr.sqrt ((s ^ 2 - 1) ^ 2);
    letTensor distinct : Vec n :=
      ∑ᵀ (j) over [pivot[j] as p, realIndex[j] as r, imagIndex[j] as i] =>
        1 - (1 - Expr.toReal (Expr.delta p)) * (1 - kronecker r (-1)) * kronecker r i;
    letTensor owns : ⟨.int,[n,width]⟩ :=
      ∑ᵀ (j,k) over [pivot[j] as p, realIndex[j] as r, imagIndex[j] as i] =>
        (1 - Expr.delta p) * (1 - (1 - kronecker r k) * (1 - kronecker i k));
    letTensor ownerCount : Flags width := ∑ᵀ (k) over [owns[j,k] as a] => a;
    letTensor imageEq : Vec width :=
      ∑ᵀ (k) over [ownerCount[k] as c, treePivot[k] as p] =>
        Expr.toReal (kronecker (Expr.delta c) (Expr.delta p));
    letTensor localSlack : Vec width :=
      ∑ᵀ (k) over [owns[j,k] as a, value[j] as v, radius[j] as r] =>
        Expr.toReal a * (v-r);
    letTensor slackLe : Vec width :=
      ∑ᵀ (k) over [treePivot[k] as p, localSlack[k] as v, factor[] as t, treeSlack[k] as s, ε[] as e] =>
        e + (1 - Expr.toReal (Expr.delta p)) * (t*v - s);
    yieldTensors [signEq, distinct, imageEq, slackLe]

/-- An injection from the two neg-column copies to tree columns is given by
two arrays of integer images. Count collisions across the two copies together,
check each image's owner and compare the projected column entries. -/
def columnPlacement (width neg cols : Nat) (node : Nat) :
    TensorMap [Flags neg, Flags neg, Flags cols, Mat width cols, Mat width neg, Mat width neg, R0]
      [Vec cols, Vec neg, Vec neg, Mat width neg, Mat width neg] :=
  tensorMap [placeRe, placeIm, owner, columns, expectedRe, expectedIm, ε] =>
    letTensor countRe : Flags cols := ∑ᵀ (c) over [placeRe[j] as v] => kronecker v c;
    letTensor countIm : Flags cols := ∑ᵀ (c) over [placeIm[j] as v] => kronecker v c;
    letTensor injective : Vec cols :=
      ∑ᵀ (c) over [countRe[c] as a, countIm[c] as b] => 2 - Expr.toReal (a+b);
    letTensor ownerRe : Vec neg :=
      ∑ᵀ (j) over [placeRe[j] as v, owner[c] as id] => kronecker c v * kronecker id (.integer node);
    letTensor ownerIm : Vec neg :=
      ∑ᵀ (j) over [placeIm[j] as v, owner[c] as id] => kronecker c v * kronecker id (.integer node);
    letTensor selectedRe : Mat width neg :=
      ∑ᵀ (i,j) over [placeRe[j] as v, columns[i,c] as a] => kronecker c v * a;
    letTensor selectedIm : Mat width neg :=
      ∑ᵀ (i,j) over [placeIm[j] as v, columns[i,c] as a] => kronecker c v * a;
    letTensor equalRe : Mat width neg :=
      ∑ᵀ (i,j) over [selectedRe[i,j] as a, expectedRe[i,j] as b, ε[] as e] =>
        e - Expr.sqrt ((a-b) ^ 2);
    letTensor equalIm : Mat width neg :=
      ∑ᵀ (i,j) over [selectedIm[i,j] as a, expectedIm[i,j] as b, ε[] as e] =>
        e - Expr.sqrt ((a-b) ^ 2);
    yieldTensors [injective, ownerRe, ownerIm, equalRe, equalIm]

end AlpogeBuckmaster.Translation.ComplexNode
