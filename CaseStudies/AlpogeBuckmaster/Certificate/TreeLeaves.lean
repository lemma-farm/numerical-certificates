import Certificate.SignedTree
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode ComplexNode

/-- Read rows from the common embedding table using zero-based row addresses. -/
def gatherRows (rows total width : Nat) : TensorMap [Flags rows, CMat total width] [CMat rows width] :=
  tensorMap [address, embedding] =>
    letTensor gather : CMat rows width :=
      ∑ᵀ (r,j) over [address[r] as id, embedding[k,j] as a] => δ[k, id] * a;
    yieldTensors [gather]

/-- Restrict the same cell form to one ordered pair of coordinate parts. -/
def maskCellPiece (rows : Nat) (left right : ℤ) : TensorMap [Flags rows, CMat rows rows] [CMat rows rows] :=
  tensorMap [part, form] =>
    letTensor piece : CMat rows rows :=
      ∑ᵀ (a,b) over [part[a] as l, part[b] as r, form[a,b] as q] =>
        δ[l, .integer left] * δ[r, .integer right] * q;
    yieldTensors [piece]

/-- Real part of the Hermitian pullback, with the credit scale supplied by the leaf kind. -/
def realPullback (rows width scale : Nat) : TensorMap [CMat rows width, CMat rows rows] [Mat width width] :=
  tensorMap [embedding, form] =>
    letTensor product : CMat rows width :=
      ∑ᵀ (a,j) over [form[a,b] as q, embedding[b,j] as u] => q * u;
    letTensor pullback : Mat width width :=
      ∑ᵀ (i,j) over [embedding[a,i] as u, product[a,j] as v] =>
        Expr.toReal (.integer scale) * (Expr.pair u.re (-u.im) * v).re;
    yieldTensors [pullback]

/-- Each null-pair leaf uses one sign of the same input matrix. -/
def signedNull (width : Nat) (positive : Bool) : TensorMap [Mat width width] [Mat width width] :=
  tensorMap [form] =>
    letTensor signedForm : Mat width width :=
      ∑ᵀ (i,j) over [form[i,j] as a] => if positive then a else -a;
    yieldTensors [signedForm]

/-- For each leaf, compare its owner with the owner at the supplied partner address. -/
def matchLeafOwners (leaves : Nat) : TensorMap [Flags leaves, Flags leaves] [Vec leaves] :=
  tensorMap [owner, partner] =>
    letTensor agreement : Vec leaves :=
      ∑ᵀ (l) over [owner[l] as u, partner[l] as id, owner[r] as v] => δ[id, r] * δ[u, v];
    yieldTensors [agreement]

end AlpogeBuckmaster.Translation.SignedTree
