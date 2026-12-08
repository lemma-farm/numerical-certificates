import Translation.CellReductionCreditScalar
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.CellReductionPivot
open NumericalCertificates RealNode
open CellReductionCredit (ScalarMap scalarAt scalarCoord scalarAt_eval constant constant_eval)
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

inductive Arithmetic where
  | add | sub | mul | div

def Arithmetic.scalar (op : Arithmetic) (a b : ℝ) : ℝ :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .div => a/b

private def Arithmetic.formula (op : Arithmetic) (a b : Expr V .real) : Expr V .real :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .div => a/b

private def bin (op : Arithmetic) : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor c : R0 := ∑ᵀ over [a,b] => op.formula a b;
    yieldTensors [c]

def binary (op : Arithmetic) (a b : ScalarMap P) : ScalarMap P :=
  (a.pairMaps b).pipeMaps (bin op)

private theorem bin_eval (op : Arithmetic) (a b : ℝ) (o : Coord []) :
    ((bin op).eval (.cons (fun _ => a) (.cons (fun _ => b) .nil))).get .here o =
      op.scalar a b := by
  have eval (op : Arithmetic) : ((bin op).eval (.cons (fun _ => a) (.cons (fun _ => b) .nil))).get .here o =
      ∑ _ : Coord [], ∑ _ : Coord [], op.scalar a b := by
    cases op <;> rfl
  rw [eval]
  simp [Coord]

@[simp] theorem binary_eval (op : Arithmetic) (a b : ScalarMap P) (w : Tensor P) :
    scalarAt (binary op a b) w = op.scalar (scalarAt a w) (scalarAt b w) := by
  unfold binary scalarAt
  rw [pipeMaps_eval, pairMaps_eval, scalarAt_eval a w, scalarAt_eval b w]
  exact bin_eval _ _ _ _

private def powerKernel (e : ℕ) : TensorMap [R0] [R0] :=
  tensorMap [a] =>
    letTensor v : R0 := ∑ᵀ over [a] => a^e;
    yieldTensors [v]

def power (a : ScalarMap P) (e : ℕ) : ScalarMap P := a.pipeMaps (powerKernel e)

@[simp] theorem power_eval (a : ScalarMap P) (e : ℕ) (w : Tensor P) :
    scalarAt (power a e) w = (scalarAt a w)^e := by
  unfold power scalarAt
  rw [pipeMaps_eval, scalarAt_eval a w]
  change (∑ _ : Coord [], (scalarAt a w)^e) = _
  simp [Coord, Tuple.get]

def finiteSum (maps : List (ScalarMap P)) : ScalarMap P :=
  maps.foldr (binary .add) (constant 0)

@[simp] theorem finiteSum_eval (maps : List (ScalarMap P)) (w : Tensor P) :
    scalarAt (finiteSum maps) w = (maps.map (scalarAt · w)).sum := by
  induction maps with
  | nil => simp [finiteSum]
  | cons a maps ih =>
    change scalarAt (binary .add a (finiteSum maps)) w = _
    rw [binary_eval, Arithmetic.scalar, ih]
    rfl

private def matrixEntry (i : Fin m) (j : Fin n) : TensorMap [Mat m n] [R0] :=
  tensorMap [A] =>
    letTensor v : R0 := ∑ᵀ over [A[k,l] as a] => δ[k,.integer i.val]*δ[l,.integer j.val]*a;
    yieldTensors [v]

def entry (A : TensorMap [P] [Mat m n]) (i : Fin m) (j : Fin n) : ScalarMap P :=
  A.pipeMaps (matrixEntry i j)

@[simp] theorem entry_eval (A : TensorMap [P] [Mat m n]) (w : Tensor P) (i : Fin m) (j : Fin n) :
    scalarAt (entry A i j) w = ((A.eval (.cons w .nil)).get .here) (pairCoord i j) := by
  unfold scalarAt entry
  rw [pipeMaps_eval]
  generalize A.eval (.cons w .nil) = out
  cases out with
  | cons a rest =>
    cases rest
    change (∑ u : Coord [m,n], gate (u 0) i * gate (u 1) j * a u) = a (pairCoord i j)
    rw [sumMatrix]
    change (∑ k : Fin m, ∑ l : Fin n, gate k i * gate l j * a (pairCoord k l)) = _
    simp [gate_eq, ite_mul]

end
end AlpogeBuckmaster.Translation.CellReductionPivot
