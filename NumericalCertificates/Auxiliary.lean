import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Basic
import NumericalCertificates.DSL
import NumericalCertificates.Real

namespace NumericalCertificates
open Expr

@[simp] theorem Expr.eval_magnitude_int (x : Expr V .int) (env : ∀ {k}, V k → Scalar k) :
    (|x|).eval env = |((x.eval env : ℤ) : ℝ)| := by
  change Real.sqrt (((x.eval env : ℤ) : ℝ) ^ 2) = _
  exact Real.sqrt_sq_eq_abs _

@[simp] theorem Expr.eval_magnitude_real (x : Expr V .real) (env : ∀ {k}, V k → Scalar k) :
    (|x|).eval env = |(x.eval env : ℝ)| := by
  exact Real.sqrt_sq_eq_abs _

@[simp] theorem Expr.eval_magnitude_complex (z : Expr V .complex) (env : ∀ {k}, V k → Scalar k) :
    (|z|).eval env = ‖(z.eval env : ℂ)‖ := by
  change Real.sqrt ((z.eval env).re ^ 2 + (z.eval env).im ^ 2) = _
  simp only [Complex.norm_def, Complex.normSq_apply, sq]

theorem Expr.eval_sumRange (env : ∀ {k}, V k → Scalar k) (n : ℕ) (f : ℕ → Expr V .real) :
    (Expr.sumRange n f).eval env = ∑ j ∈ Finset.range n, (f j).eval env := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Expr.sumRange, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Expr.sumRange n f).eval env + (f n).eval env = _
    rw [ih, Finset.sum_range_succ]

abbrev matrix (m n : Nat) : TensorTy := ⟨.real, [m, n]⟩
abbrev vector (k : Kind) (n : Nat) : TensorTy := ⟨k, [n]⟩

@[deprecated indexEq +typeChanged (since := "2026-11-21")]
def mask (i j : Expr V .int) : Expr V .real := toReal (delta (i - j))

def cis (x : Expr V .real) : Expr V .complex := pair (cos x) (sin x)

def matmul (m k n : Nat) :=
  tensorMap [A : matrix m k, B : matrix k n] → [matrix m n] =>
    letTensor C : matrix m n :=
      ∑ᵀ (u,v) over [A[u,j] as a, B[j,v] as b] =>
        a * b;
    yieldTensors [C]

def sparseToDense (m n nnz : Nat) :=
  tensorMap [rows : vector .int nnz, cols : vector .int nnz, vals : vector .real nnz] → [matrix m n] =>
    letTensor dense : matrix m n :=
      ∑ᵀ (i,j) over [rows[p] as row, cols[p] as col, vals[p] as a] =>
        a * δ[row, i] * δ[col, j];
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

theorem sumMatrix {m n : Nat} {M : Type*} [AddCommMonoid M] (f : Coord [m,n] → M) :
    ∑ u, f u = ∑ i : Fin m, ∑ j : Fin n, f (pairCoord i j) :=
  ((coordEquiv m n).sum_comp f).symm.trans (Fintype.sum_prod_type (fun p : Fin m × Fin n => f (pairCoord p.1 p.2)))

private def weight {m n : Nat} (a : Fin m) (b : Fin n) : ℝ :=
  ((if (a.val : ℤ) - b.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem weight_eq (a b : Fin n) : weight a b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · simp [weight, h]
  · have h' : a.val ≠ b.val := fun eq => h (Fin.ext eq)
    simp [weight, sub_eq_zero, h, h']

/-- Select a single entry of a real matrix by contracting its two indices.
The first indicator comes from the summand and the second from a repeated DSL index. -/
theorem sum_delta_matrix (v : Tensor (matrix m n)) (i : Fin m) (j : Fin n) :
    (∑ u : Coord [m,n],
      ((if (↑(u 0).val : ℤ) - i.val = 0 then 1 else 0 : ℤ) : ℝ) * v u *
      ((if (↑j.val : ℤ) - (u 1).val = 0 then 1 else 0 : ℤ) : ℝ)) = v (pairCoord i j) := by
  rw [sumMatrix]
  change (∑ a : Fin m, ∑ b : Fin n, weight a i * v (pairCoord a b) * weight j b) = _
  simp [weight_eq, mul_ite, ite_mul]

theorem matmul_apply (A : Tensor (matrix m k)) (B : Tensor (matrix k n))
    (u : Fin m) (v : Fin n) :
    ((matmul m k n).eval (.cons A (.cons B .nil))).get .here (pairCoord u v) =
      ∑ j : Fin k, A (pairCoord u j) * B (pairCoord j v) := by
  change (∑ a : Coord [m,k], ∑ b : Coord [k,n],
    A a * B b * weight u (a ⟨0, by dsimp; decide⟩) *
    weight (a ⟨1, by dsimp; decide⟩) (b ⟨0, by dsimp; decide⟩) * weight v (b ⟨1, by dsimp; decide⟩)) = _
  simp_rw [sumMatrix]
  change (∑ i : Fin m, ∑ j : Fin k, ∑ h : Fin k, ∑ l : Fin n,
    A (pairCoord i j) * B (pairCoord h l) * weight u i * weight j h * weight v l) = _
  simp [weight_eq, mul_ite, Finset.sum_ite_irrel]

def vecCoord {n : Nat} (x : Fin n) : Coord [n] := Fin.cases x (fun i => Fin.elim0 i)

private def vecEquiv (n : Nat) : Fin n ≃ Coord [n] where
  toFun := vecCoord
  invFun i := i ⟨0, Nat.zero_lt_succ 0⟩
  left_inv _ := rfl
  right_inv i := by
    funext a
    exact Fin.cases rfl (fun b => Fin.elim0 b) a

theorem sumVector {n : Nat} {M : Type*} [AddCommMonoid M] (f : Coord [n] → M) :
    ∑ u, f u = ∑ i : Fin n, f (vecCoord i) := ((vecEquiv n).sum_comp f).symm

private def intWeight (x y : ℤ) : ℝ := ((if x - y = 0 then 1 else 0 : ℤ) : ℝ)

/-- Read a real vector at a natural index, extending by zero outside its shape. -/
def vectorEntry (v : Tensor (vector .real n)) (k : ℕ) : ℝ :=
  if h : k < n then v (vecCoord ⟨k,h⟩) else 0

/-- Denotation of a contraction that selects a vector entry with `δ[i,k]`. -/
theorem sum_delta_vector (v : Tensor (vector .real n)) (k : ℕ) :
    (∑ u : Coord [n], ((if (↑(u 0).val : ℤ) - k = 0 then 1 else 0 : ℤ) : ℝ) * v u) =
      vectorEntry v k := by
  by_cases hk : k < n
  · let j : Fin n := ⟨k,hk⟩
    rw [sumVector, vectorEntry, dite_eq_left hk]
    change (∑ i : Fin n, weight i j * v (vecCoord i)) = v (vecCoord j)
    simp [weight_eq, ite_mul]
  · have miss (u : Coord [n]) : ((u 0).val : ℤ) - k ≠ 0 := by
      have hu : (u 0).val < n := (u 0).isLt
      omega
    simp [miss, vectorEntry, hk]

theorem sum_delta_vector_fin (v : Tensor (vector .real n)) (j : Fin n) :
    (∑ u : Coord [n], ((if (↑(u 0).val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ) * v u) =
      v (vecCoord j) := by
  simpa only [vectorEntry, dite_eq_left j.isLt] using sum_delta_vector v j.val

/-- Embedding a univariate basis polynomial along one coordinate and evaluating
at a point gives its ordinary evaluation at that coordinate. -/
theorem eval_axis_polynomial {R σ : Type*} [CommSemiring R] (point : σ → R)
    (axis : σ) (p : Polynomial R) :
    MvPolynomial.eval point (Polynomial.aeval (MvPolynomial.X axis : MvPolynomial σ R) p) =
      p.eval (point axis) := by
  change MvPolynomial.aeval point (Polynomial.aeval (MvPolynomial.X axis : MvPolynomial σ R) p) = _
  simpa only [MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval] using
    (Polynomial.aeval_algHom_apply (MvPolynomial.aeval point : MvPolynomial σ R →ₐ[R] R)
      (MvPolynomial.X axis) p).symm

open Polynomial in
/-- Coefficient of the increment in an affine power, including orders above its degree. -/
theorem coeff_affine_pow {R : Type*} [CommSemiring R] (z s : R) (p k : ℕ) :
    ((C z + C s * X)^p).coeff k = (p.choose k : R) * z^(p-k) * s^k := by
  have h := comp_C_mul_X_coeff (p := (X + C z)^p) (r := s) (n := k)
  rw [pow_comp, add_comp, X_comp, C_comp, coeff_X_add_C_pow] at h
  simpa only [add_comm (C z), mul_comm (p.choose k : R)] using h

open Polynomial in
/-- Recover the ordinary derivative from the coefficient of the local expansion. -/
theorem factorial_mul_taylor_coeff {R : Type*} [CommSemiring R] (P : Polynomial R)
    (z : R) (k : ℕ) :
    (k.factorial : R) * (taylor z P).coeff k = (derivative^[k] P).eval z := by
  rw [taylor_coeff, ← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul]

section CoordinatePolynomials
open Polynomial MvPolynomial

variable {R σ : Type*} [CommSemiring R]

/-- A coordinate partial acts as the ordinary derivative on a univariate
polynomial embedded in that coordinate. -/
theorem pderiv_aeval_coordinate (i : σ) (P : Polynomial R) :
    pderiv i (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ R) P) =
      Polynomial.aeval (MvPolynomial.X i) (derivative P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [map_add,hp,hq]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, pderiv_C_mul, pderiv_pow,
      pderiv_X_self, mul_one, derivative_monomial, map_mul, map_natCast, mul_assoc]

/-- A polynomial in a different coordinate has zero partial derivative. -/
theorem pderiv_aeval_other {i j : σ} (h : i ≠ j) (P : Polynomial R) :
    pderiv i (Polynomial.aeval (MvPolynomial.X j : MvPolynomial σ R) P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp [hp,hq]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, pderiv_C_mul, pderiv_pow,
      pderiv_X_of_ne h.symm, mul_zero]

theorem iterate_pderiv_sum {ι : Type*} (i : σ) (k : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (pderiv i)^[k] (∑ v ∈ s, f v) = ∑ v ∈ s, (pderiv i)^[k] (f v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_sum]

/-- Mixed partials of a separated polynomial differentiate each univariate
factor at its own order and preserve the scalar coefficient. -/
theorem mixed_pderiv_separated {i j : σ} (h : i ≠ j) (k l : ℕ) (c : R) (P Q : Polynomial R) :
    (pderiv j)^[l] ((pderiv i)^[k] (MvPolynomial.C c *
      Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ R) P * Polynomial.aeval (MvPolynomial.X j) Q)) =
      MvPolynomial.C c * Polynomial.aeval (MvPolynomial.X i) (derivative^[k] P) *
        Polynomial.aeval (MvPolynomial.X j) (derivative^[l] Q) := by
  have first : (pderiv i)^[k] (MvPolynomial.C c *
      Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ R) P * Polynomial.aeval (MvPolynomial.X j) Q) =
      MvPolynomial.C c * Polynomial.aeval (MvPolynomial.X i) (derivative^[k] P) * Polynomial.aeval (MvPolynomial.X j) Q := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih, pderiv_mul, pderiv_C, zero_mul, zero_add,
        pderiv_aeval_coordinate, pderiv_aeval_other h, mul_zero, add_zero]
  rw [first]
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [Function.iterate_succ_apply', ih, pderiv_mul, pderiv_C, zero_mul, zero_add,
      pderiv_aeval_coordinate, pderiv_aeval_other h.symm, mul_zero]

end CoordinatePolynomials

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
      weight (p ⟨0, Nat.zero_lt_succ 0⟩) (h ⟨0, Nat.zero_lt_succ 0⟩)) = _
  simp_rw [sumVector]
  change (∑ p : Fin nnz, ∑ q : Fin nnz, ∑ h : Fin nnz,
    vals (vecCoord h) * intWeight (rows (vecCoord p)) i.val *
      intWeight (cols (vecCoord q)) j.val * weight p q * weight p h) = _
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

/-- One existential witness together with the input-uniform inclusion it certifies. -/
abbrev Certificate.witness (c : Certificate P T) :=
  {p : Tensor P // ∀ x : Tuple Tensor T, c.premise.Mem p x → c.conclusion.Mem p x}

/-- Hide the signatures so that a list can contain unrelated certificates. -/
structure PackedCertificate where
  parameter : TensorTy
  inputs : List TensorTy
  claim : Certificate parameter inputs

def Certificate.pack (c : Certificate P T) : PackedCertificate := ⟨P, T, c⟩

structure CertificateBundle where
  claims : List PackedCertificate

abbrev CertificateBundle.witness (b : CertificateBundle) :=
  Tuple (fun item => item.claim.witness) b.claims

def CertificateBundle.ofList (cs : List PackedCertificate) : CertificateBundle := ⟨cs⟩

def CertificateBundle.append (a b : CertificateBundle) : CertificateBundle :=
  ⟨a.claims ++ b.claims⟩

def CertificateBundle.appendWitness {a b : CertificateBundle}
    (u : a.witness) (v : b.witness) : (a.append b).witness := u.append v

/-- Bundling preserves the individual existential and universal quantifiers. -/
theorem CertificateBundle.nonempty_witness_iff (b : CertificateBundle) :
    Nonempty b.witness ↔ ∀ c ∈ b.claims, c.claim.Valid := by
  obtain ⟨cs⟩ := b
  change Nonempty (Tuple (fun c : PackedCertificate => c.claim.witness) cs) ↔ _
  induction cs with
  | nil => exact ⟨(fun _ _ h => by cases h), fun _ => ⟨.nil⟩⟩
  | cons c cs ih =>
    constructor
    · rintro ⟨bundle⟩ item hi
      cases bundle with
      | cons w ws =>
        rcases List.mem_cons.mp hi with eq | hi
        · subst item
          exact ⟨w.val, w.property⟩
        · exact ih.mp ⟨ws⟩ item hi
    · intro h
      obtain ⟨p, hp⟩ := h c (by simp)
      obtain ⟨ws⟩ := ih.mpr (fun item hi => h item (List.mem_cons_of_mem _ hi))
      exact ⟨.cons ⟨p, hp⟩ ws⟩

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

/-- All weak comparisons use the same universally quantified positive slack.
For fixed data, a + ε is positive for every ε > 0 exactly when a ≥ 0. -/
theorem nonnegative_iff_positive_slack (a : ℝ) :
    0 ≤ a ↔ ∀ ε : ℝ, 0 < ε → 0 < a + ε := by
  constructor
  · intro h ε hε
    exact add_pos_of_nonneg_of_pos h hε
  · intro h
    by_contra! hn
    have := h (-a) (neg_pos.mpr hn)
    simp at this

noncomputable section

/-- Decode the same entries and orientation used by the DSL contraction. -/
def frameMatrix (a : Tensor (matrix k k)) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => a (pairCoord i j)

/-- A single inverse works at every positive slack. This converts the residual
used by the indexed certificate into the raw frame invertibility condition. -/
theorem frame_unit_of_inverse_residual (a b : Tensor (matrix k k))
    (h : ∀ ε : ℝ, 0 < ε → ∀ i j : Fin k,
      0 < ε - |((matmul k k k).eval (.cons a (.cons b .nil))).get .here (pairCoord i j)
        - (if i = j then 1 else 0)|) :
    IsUnit (frameMatrix a) := by
  have hab : frameMatrix a * frameMatrix b = 1 := by
    ext i j
    have he := h (|((matmul k k k).eval (.cons a (.cons b .nil))).get .here (pairCoord i j)
        - (if i = j then 1 else 0)|)
    by_contra hne
    have ne : ((matmul k k k).eval (.cons a (.cons b .nil))).get .here (pairCoord i j)
        ≠ (if i = j then 1 else 0) := by
      simpa [matmul_apply, Matrix.mul_apply, Matrix.one_apply, frameMatrix] using hne
    simpa using he (abs_pos.mpr (sub_ne_zero.mpr ne)) i j
  exact .of_mul_eq_one _ hab

/-- The inverse tensor adds no mathematical strength to the paper's condition. -/
theorem frame_unit_iff (a : Tensor (matrix k k)) :
    IsUnit (frameMatrix a) ↔ ∃ b : Tensor (matrix k k), ∀ ε : ℝ, 0 < ε → ∀ i j : Fin k,
      0 < ε - |((matmul k k k).eval (.cons a (.cons b .nil))).get .here (pairCoord i j)
        - (if i = j then 1 else 0)| := by
  constructor
  · intro hu
    obtain ⟨B,hB⟩ := hu.exists_right_inv
    let b : Tensor (matrix k k) := fun x => B (x 0) (x 1)
    have hb (i j : Fin k) : b (pairCoord i j) = B i j := rfl
    refine ⟨b, fun ε hε i j => ?_⟩
    have he := congrArg (fun C : Matrix (Fin k) (Fin k) ℝ => C i j) hB
    have hv : ((matmul k k k).eval (.cons a (.cons b .nil))).get .here (pairCoord i j)
        = (if i = j then 1 else 0) := by
      simpa [matmul_apply, Matrix.mul_apply, Matrix.one_apply, frameMatrix, hb] using he
    simpa [hv] using hε
  · rintro ⟨b,hb⟩
    exact frame_unit_of_inverse_residual a b hb

end

/-- The local secant test bounds the exact operator norm used by
ShiftNumbersBounded, including the total fderiv at exceptional points. -/
theorem norm_fderiv_of_secants {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) {δ b : ℝ}
    (hδ : 0 < δ) (hb : 0 ≤ b)
    (test : ∀ h : E, ‖h‖ ≤ δ → ‖f (x+h)-f x‖ ≤ b*‖h‖) :
    ‖fderiv ℝ f x‖ ≤ b := by
  apply norm_fderiv_le_of_lip' ℝ hb
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hh : ‖y-x‖ ≤ δ := by simpa [dist_eq_norm] using (show dist y x < δ from hy).le
  simpa [add_comm x] using test (y-x) hh

namespace TensorMap

private abbrev Agrees (r : Ren Γ Δ) (a : Tuple Tensor Γ) (b : Tuple Tensor Δ) :=
  ∀ {t} (i : Slot Γ t), b.get (r i) = a.get i

private theorem selected_rename (r : Ren Γ Δ) (a : Tuple Tensor Γ) (b : Tuple Tensor Δ)
    (h : Agrees r a b) (refs : Tuple (Slot Γ) ts) :
    selectTensors b (renameRefs r refs) = selectTensors a refs := by
  induction refs with
  | nil => rfl
  | cons i rest ih => simp only [renameRefs, selectTensors, h i, ih]

private theorem renamed_step (r : Ren Γ Δ) (a : Tuple Tensor Γ) (b : Tuple Tensor Δ)
    (h : Agrees r a b) (st : Step Γ t) : (renameStep r st).eval b = st.eval a := by
  cases st with
  | range => rfl
  | sum refs body =>
    simp only [renameStep, Step.eval, selected_rename r a b h refs]

private theorem inline_eval (m : TensorMap Γ ts) (r : Ren Γ Δ)
    (a : Tuple Tensor Γ) (b : Tuple Tensor Δ) (h : Agrees r a b)
    (cont : ∀ {Ξ}, Ren Δ Ξ → Tuple (Slot Ξ) ts → TensorMap Ξ outs)
    (finish : Tuple Tensor ts → Tuple Tensor outs)
    (hc : ∀ {Ξ} (e : Ren Δ Ξ) refs (ctx : Tuple Tensor Ξ), Agrees e b ctx →
      (cont e refs).eval ctx = finish (selectTensors ctx refs)) :
    (inlineMap r m cont).eval b = finish (m.eval a) := by
  induction m generalizing Δ with
  | ret refs =>
    change (cont (fun i => i) (renameRefs r refs)).eval b = _
    rw [hc _ _ _ (fun _ => rfl), selected_rename r a b h]
    rfl
  | bind st tail ih =>
    change (inlineMap (liftRen r) tail _).eval (.cons ((renameStep r st).eval b) b) =
      finish (tail.eval (.cons (st.eval a) a))
    apply ih
    · intro t i
      cases i with
      | here => exact renamed_step r a b h st
      | next i => exact h i
    · intro Ξ e refs ctx he
      apply hc
      intro t i
      exact he (.next i)

private theorem select_get (env : Tuple Tensor Γ) (refs : Tuple (Slot Γ) ts) (i : Slot ts t) :
    (selectTensors env refs).get i = env.get (refs.get i) := by
  induction refs with
  | nil => cases i
  | cons j rest ih => cases i with
    | here => rfl
    | next i => exact ih i

theorem pipeMaps_eval (f : TensorMap Γ Δ) (g : TensorMap Δ Θ) (env : Tuple Tensor Γ) :
    (pipeMaps f g).eval env = g.eval (f.eval env) := by
  apply inline_eval f (fun i => i) env env (fun _ => rfl) _ (fun x => g.eval x)
  intro Ξ _ refs ctx _
  apply inline_eval g (fun i => refs.get i) (selectTensors ctx refs) ctx
    (fun i => (select_get ctx refs i).symm) _ id
  intros
  rfl

private theorem select_append (env : Tuple Tensor Γ) (xs : Tuple (Slot Γ) Δ) (ys : Tuple (Slot Γ) Θ) :
    selectTensors env (xs.append ys) = (selectTensors env xs).append (selectTensors env ys) := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp only [selectTensors, Tuple.append, ih]

theorem pairMaps_eval (f : TensorMap Γ Δ) (g : TensorMap Γ Θ) (env : Tuple Tensor Γ) :
    (pairMaps f g).eval env = (f.eval env).append (g.eval env) := by
  apply inline_eval f (fun i => i) env env (fun _ => rfl) _ (fun xs => xs.append (g.eval env))
  intro Ξ r xs ctx hr
  apply inline_eval g r env ctx hr _ (fun ys => (selectTensors ctx xs).append ys)
  intro Ξ' e ys ctx' he
  change selectTensors ctx' ((renameRefs e xs).append ys) = _
  rw [select_append, selected_rename e ctx ctx' he]

end TensorMap

private abbrev sig (ss : List Shape) := ss.map fun s => (⟨.real, s⟩ : TensorTy)

theorem allPositive_append (s t : List Shape) (x : Tuple Tensor (sig s)) (y : Tuple Tensor (sig t)) :
    allPositive (s++t) (cast (by simp [sig]) (x.append y)) ↔ allPositive s x ∧ allPositive t y := by
  induction s with
  | nil => cases x; simp [allPositive, Tuple.append, sig]
  | cons a s ih =>
    cases x with
    | cons v vs =>
      have h : sig s ++ sig t = sig (s++t) := by simp [sig]
      have cons_cast {ts us : List TensorTy} (e : ts = us) (w : Tuple Tensor ts) :
          cast (congrArg (fun c => Tuple Tensor (⟨.real, a⟩ :: c)) e) (Tuple.cons v w) =
            Tuple.cons v (cast (congrArg (Tuple Tensor) e) w) := by cases e; rfl
      change allPositive (a :: (s++t)) (cast _ (Tuple.cons v (vs.append y))) ↔ _
      rw [cons_cast h]
      simp only [allPositive, ih, and_assoc]

theorem Region.inter_mem (a b : Region P T) (w : Tensor P) (x : Tuple Tensor T) :
    (a.inter b).Mem w x ↔ a.Mem w x ∧ b.Mem w x := by
  have run_cast {u v : List TensorTy} (h : u = v) (m : TensorMap (P :: T) u) :
      (cast (congrArg (TensorMap (P :: T)) h) m).eval (.cons w x) =
        cast (congrArg (Tuple Tensor) h) (m.eval (.cons w x)) := by cases h; rfl
  have e : sig a.shapes ++ sig b.shapes = sig (a.shapes ++ b.shapes) := by simp [sig]
  change allPositive (a.shapes++b.shapes) ((cast (congrArg (TensorMap (P :: T)) e)
    (TensorMap.pairMaps a.residuals b.residuals)).eval (.cons w x)) ↔ _
  rw [run_cast e, TensorMap.pairMaps_eval]
  apply allPositive_append

end NumericalCertificates
