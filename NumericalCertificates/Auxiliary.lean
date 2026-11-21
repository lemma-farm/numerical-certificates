import NumericalCertificates.DSL
import NumericalCertificates.Real

namespace NumericalCertificates
open Expr

abbrev matrix (m n : Nat) : TensorTy := ⟨.real, [m, n]⟩
abbrev vector (k : Kind) (n : Nat) : TensorTy := ⟨k, [n]⟩

def mask (i j : Expr V .int) : Expr V .real := toReal (delta (i - j))

def cis (x : Expr V .real) : Expr V .complex := pair (cos x) (sin x)

def matmul (m k n : Nat) :
    TensorMap [matrix m k, matrix k n] [matrix m n] :=
  tensorMap [A, B] =>
    letTensor C : matrix m n :=
      ∑ᵀ (u,v) over [A[i,j] as a, B[h,l] as b] =>
        a * b * mask u i * mask v l * mask j h;
    yieldTensors [C]

def sparseToDense (m n nnz : Nat) :
    TensorMap [vector .int nnz, vector .int nnz, vector .real nnz] [matrix m n] :=
  tensorMap [rows, cols, vals] =>
    letTensor dense : matrix m n :=
      ∑ᵀ (i,j) over [rows[p] as row, cols[q] as col, vals[h] as a] =>
        a * mask row i * mask col j * mask p q * mask q h;
    yieldTensors [dense]


def pairCoord {m n : Nat} (x : Fin m) (y : Fin n) : Coord [m,n] :=
  Fin.cases x (Fin.cases y (fun i => Fin.elim0 i))

private def coordEquiv (m n : Nat) : Fin m × Fin n ≃ Coord [m,n] where
  toFun p := pairCoord p.1 p.2
  invFun i := (i ⟨0, by dsimp; decide⟩, i ⟨1, by dsimp; decide⟩)
  left_inv _ := rfl
  right_inv i := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · rfl
    refine Fin.cases ?_ (fun c => Fin.elim0 c) b
    rfl

private theorem sumMatrix {m n : Nat} (f : Coord [m,n] → ℝ) :
    ∑ u, f u = ∑ i : Fin m, ∑ j : Fin n, f (pairCoord i j) :=
  ((coordEquiv m n).sum_comp f).symm.trans (Fintype.sum_prod_type (fun p : Fin m × Fin n => f (pairCoord p.1 p.2)))

private def weight {m n : Nat} (a : Fin m) (b : Fin n) : ℝ :=
  ((if (a.val : ℤ) - b.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem weight_eq (a b : Fin n) : weight a b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · simp [weight, h]
  · have h' : a.val ≠ b.val := fun eq => h (Fin.ext eq)
    simp [weight, sub_eq_zero, h, h']

theorem matmul_apply (A : Tensor (matrix m k)) (B : Tensor (matrix k n))
    (u : Fin m) (v : Fin n) :
    ((matmul m k n).eval (.cons A (.cons B .nil))).get .here (pairCoord u v) =
      ∑ j : Fin k, A (pairCoord u j) * B (pairCoord j v) := by
  change (∑ a : Coord [m,k], ∑ b : Coord [k,n],
    A a * B b * weight u (a ⟨0, by dsimp; decide⟩) * weight v (b ⟨1, by dsimp; decide⟩) *
    weight (a ⟨1, by dsimp; decide⟩) (b ⟨0, by dsimp; decide⟩)) = _
  simp_rw [sumMatrix]
  change (∑ i : Fin m, ∑ j : Fin k, ∑ h : Fin k, ∑ l : Fin n,
    A (pairCoord i j) * B (pairCoord h l) * weight u i * weight v l * weight j h) = _
  simp [weight_eq, mul_ite, Finset.sum_ite_irrel]

def vecCoord {n : Nat} (x : Fin n) : Coord [n] := Fin.cases x (fun i => Fin.elim0 i)

private def vecEquiv (n : Nat) : Fin n ≃ Coord [n] where
  toFun := vecCoord
  invFun i := i ⟨0, Nat.zero_lt_succ 0⟩
  left_inv _ := rfl
  right_inv i := by
    funext a
    exact Fin.cases rfl (fun b => Fin.elim0 b) a

private theorem sumVector {n : Nat} (f : Coord [n] → ℝ) :
    ∑ u, f u = ∑ i : Fin n, f (vecCoord i) := ((vecEquiv n).sum_comp f).symm

private def intWeight (x y : ℤ) : ℝ := ((if x - y = 0 then 1 else 0 : ℤ) : ℝ)

private theorem intWeight_eq (x y : ℤ) : intWeight x y = if x = y then 1 else 0 := by
  by_cases h : x = y <;> simp [intWeight, h, sub_eq_zero]

theorem sparseToDense_apply (rows cols : Tensor (vector .int nnz))
    (vals : Tensor (vector .real nnz)) (i : Fin m) (j : Fin n) :
    ((sparseToDense m n nnz).eval (.cons rows (.cons cols (.cons vals .nil)))).get .here
      (pairCoord i j) = ∑ p : Fin nnz,
        if rows (vecCoord p) = (i.val : ℤ) ∧ cols (vecCoord p) = (j.val : ℤ)
        then vals (vecCoord p) else 0 := by
  change (∑ p : Coord [nnz], ∑ q : Coord [nnz], ∑ h : Coord [nnz],
    vals h * intWeight (rows p) i.val * intWeight (cols q) j.val *
      weight (p ⟨0, Nat.zero_lt_succ 0⟩) (q ⟨0, Nat.zero_lt_succ 0⟩) *
      weight (q ⟨0, Nat.zero_lt_succ 0⟩) (h ⟨0, Nat.zero_lt_succ 0⟩)) = _
  simp_rw [sumVector]
  change (∑ p : Fin nnz, ∑ q : Fin nnz, ∑ h : Fin nnz,
    vals (vecCoord h) * intWeight (rows (vecCoord p)) i.val *
      intWeight (cols (vecCoord q)) j.val * weight p q * weight q h) = _
  simp [weight_eq, intWeight_eq, mul_ite]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hr : rows (vecCoord p) = (i.val : ℤ) <;> simp [hr]

/-- A certificate whose premise is unrestricted and whose only residual is the witness. -/
def positiveWitness : Certificate ⟨.real, []⟩ [] where
  premise := ⟨[], tensorMap [_p] => yieldTensors []⟩
  conclusion := ⟨[[]], tensorMap [p] => yieldTensors [p]⟩

theorem positiveWitness_valid : positiveWitness.Valid :=
  ⟨fun _ => 1, fun _ _ => ⟨fun _ => zero_lt_one, trivial⟩⟩

/-- Semantic inclusion with a specified witness, useful for composition. -/
def IncludedAt (p : Tensor P) (A B : Region P T) : Prop :=
  ∀ x, A.Mem p x → B.Mem p x

theorem includedAt_trans (h : IncludedAt p A B) (g : IncludedAt p B C) :
    IncludedAt p A C := fun x hx => g x (h x hx)

theorem valid_of_includedAt (h : IncludedAt p c.premise c.conclusion) :
    Certificate.Valid c := ⟨p, h⟩

/-- Set union in the denotation, with independent witnesses for the two inclusions. -/
theorem valid_union {P Q : TensorTy} {T : List TensorTy}
    {c : Certificate P T} {d : Certificate Q T} (hc : c.Valid) (hd : d.Valid) :
    ∃ p q, ∀ x, (c.premise.Mem p x ∨ d.premise.Mem q x) →
      (c.conclusion.Mem p x ∨ d.conclusion.Mem q x) := by
  obtain ⟨p, hp⟩ := hc
  obtain ⟨q, hq⟩ := hd
  exact ⟨p, q, fun x => Or.imp (hp x) (hq x)⟩

end NumericalCertificates
