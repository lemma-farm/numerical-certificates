import Certificate.RealNode
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.RealNode
open NumericalCertificates

noncomputable def gate (i j : Fin n) : ℝ := ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  simp [gate, sub_eq_zero, Fin.ext_iff.symm, apply_ite]

noncomputable def zeroFlag (p : ℤ) : ℝ := ((if p = 0 then 1 else 0 : ℤ) : ℝ)

structure NodeTables (n pos neg : Nat) where
  input : Tensor (Mat n n)
  base : Tensor (Mat n n)
  assembled : Tensor (Mat n n)
  front : Tensor (Mat n n)
  E : Tensor (Mat n n)
  F : Tensor (Mat n n)
  pivots : Tensor (Flags n)
  pivotValue : Tensor (Vec n)
  weight : Tensor (Vec n)
  radius : Tensor (Vec n)
  treeSlack : Tensor (Vec n)
  plusCols : Tensor (Mat n pos)
  minusCols : Tensor (Mat n neg)

def NodeTables.pivot (d : NodeTables n pos neg) (i : Fin n) : Prop := d.pivots (vecCoord i) ≠ 0

instance (d : NodeTables n pos neg) (i : Fin n) : Decidable (d.pivot i) :=
  inferInstanceAs (Decidable (d.pivots (vecCoord i) ≠ 0))

def NodeTables.args (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) :
    Tuple Tensor [Mat n n, Mat n n, Mat n n, Mat n n, Mat n n, Mat n n,
      Flags n, Vec n, Vec n, Vec n, Vec n, Mat n pos, Mat n neg, Vec n, R0] :=
  .cons d.input (.cons d.base (.cons d.assembled (.cons d.front (.cons d.E (.cons d.F
    (.cons d.pivots (.cons d.pivotValue (.cons d.weight (.cons d.radius (.cons d.treeSlack
      (.cons d.plusCols (.cons d.minusCols (.cons (fun u => x (u 0)) (.cons (fun _ => ε) .nil))))))))))))))

noncomputable def NodeTables.eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) :
    Tuple Tensor [R0, Mat n n, Mat n n, Vec n, Mat n n, Mat n n, Mat n n, Mat n n, Vec n, R0, Vec n] :=
  (residuals n pos neg).eval (d.args x ε)

/-- All eleven residuals must pass for each real test vector and positive slack. -/
def Checks (d : NodeTables n pos neg) : Prop :=
  ∀ (x : Fin n → ℝ) (ε : ℝ), 0 < ε →
    allPositive [[], [n,n], [n,n], [n], [n,n], [n,n], [n,n], [n,n], [n], [], [n]] (d.eval x ε)

end AlpogeBuckmaster.Translation.RealNode
