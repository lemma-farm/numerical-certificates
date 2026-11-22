import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode

abbrev Forms (nodes width : Nat) : TensorTy := ⟨.real, [nodes,width,width]⟩

/-- Compute every node input and its negative columns from a common tree.
Owners are zero-based. A parent of -1 encodes the root's absent parent. -/
def assemble (nodes leaves cols width : Nat) :
    TensorMap [Flags leaves, Forms leaves width, Flags nodes, Forms nodes width,
        Flags cols, Mat width cols] [Forms nodes width, ⟨.real,[nodes,width,cols]⟩] :=
  tensorMap [owner, leaf, parent, front, columnOwner, column] =>
    letTensor leafSum : Forms nodes width :=
      ∑ᵀ (ν,i,j) over [owner[l] as id, leaf[l,i,j] as a] => kronecker ν id * a;
    letTensor childSum : Forms nodes width :=
      ∑ᵀ (ν,i,j) over [parent[μ] as id, front[μ,i,j] as a] => kronecker ν id * a;
    letTensor nodeInput : Forms nodes width :=
      ∑ᵀ (ν,i,j) over [leafSum[ν,i,j] as a, childSum[ν,i,j] as b] => a + b;
    letTensor nodeColumns : ⟨.real,[nodes,width,cols]⟩ :=
      ∑ᵀ (ν,i,c) over [columnOwner[c] as id, column[i,c] as a] => kronecker ν id * a;
    yieldTensors [nodeInput, nodeColumns]

/-- The four PassesPivotCount fields. The caller chooses a valid root and enumerations
of A and B. Quantify over the vector x and every positive ε. -/
def pivotCount (nodes a b cols : Nat) (root : Fin nodes) :
    TensorMap [⟨.int,[nodes,a+b]⟩, Mat nodes (a+b), Forms nodes (a+b), Vec (a+b), R0]
      [Vec (a+b), Mat nodes (a+b), R0, R0] :=
  tensorMap [pivot, slack, front, x, ε] =>
    letTensor count : Vec (a+b) :=
      ∑ᵀ (i) over [pivot[ν,i] as p] => 1 - Expr.toReal (Expr.delta p);
    letTensor positiveSlack : Mat nodes (a+b) :=
      ∑ᵀ (ν,i) over [pivot[ν,i] as p, slack[ν,i] as s] =>
        Expr.toReal (Expr.delta p) + (1 - Expr.toReal (Expr.delta p)) * s;
    letTensor quadratic : R0 :=
      ∑ᵀ () over [front[ν,i,j] as f, x[i] as u, x[j] as v] =>
        kronecker ν (.integer (Int.ofNat root.val)) * u * f * v;
    letTensor rootNonneg : R0 := ∑ᵀ () over [quadratic[] as q, ε[] as e] => q + e;
    letTensor columnCount : R0 := ∑ᵀ () over [ε[] as e] =>
      Expr.toReal (.integer (Int.ofNat b) - .integer (Int.ofNat cols)) + e;
    yieldTensors [count, positiveSlack, rootNonneg, columnCount]


/-- Validate the owner and parent encodings before using assemble. The distinguished
root alone uses -1; every other parent and every owner must be a valid node. -/
def topology (nodes leaves cols : Nat) (root : Fin nodes) :
    TensorMap [Flags nodes, Flags leaves, Flags cols] [Vec nodes, Vec leaves, Vec cols] :=
  tensorMap [parent, leafOwner, columnOwner] =>
    letTensor nodeIds : Flags nodes := Step.range nodes;
    letTensor parentInRange : Vec nodes :=
      ∑ᵀ (j) over [parent[j] as p, nodeIds[k] as i] => kronecker p i;
    letTensor parentOk : Vec nodes :=
      ∑ᵀ (j) over [parent[j] as p, parentInRange[j] as v] =>
        kronecker j (.integer root.val) * kronecker p (-1) +
        (1 - kronecker j (.integer root.val)) * v;
    letTensor leavesOk : Vec leaves :=
      ∑ᵀ (j) over [leafOwner[j] as o, nodeIds[k] as i] => kronecker o i;
    letTensor columnsOk : Vec cols :=
      ∑ᵀ (j) over [columnOwner[j] as o, nodeIds[k] as i] => kronecker o i;
    yieldTensors [parentOk, leavesOk, columnsOk]

end AlpogeBuckmaster.Translation.SignedTree
