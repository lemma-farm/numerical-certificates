import Certificate.SignedTree
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode
noncomputable section

abbrev PivotFlags (nodes width : Nat) : TensorTy := ⟨.int, [nodes,width]⟩

def formCoord (ν : Fin nodes) (i : Fin width) (j : Fin cols) : Coord [nodes,width,cols] :=
  Fin.cases ν (pairCoord i j)

theorem sumForms {M : Type*} [AddCommMonoid M] (f : Coord [nodes,width,cols] → M) :
    ∑ u, f u = ∑ ν : Fin nodes, ∑ i : Fin width, ∑ j : Fin cols, f (formCoord ν i j) := by
  let e : Coord [nodes,width,cols] ≃ Fin nodes × (Fin width × Fin cols) :=
    { toFun := fun u => (u 0,u 1,u 2)
      invFun := fun p => formCoord p.1 p.2.1 p.2.2
      left_inv := by
        intro u
        funext q
        exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) q
      right_inv := fun _ => rfl }
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

def pivotArgs (p : Tensor (PivotFlags nodes width)) (s : Tensor (Mat nodes width))
    (f : Tensor (Forms nodes width)) (x : Fin width → ℝ) (ε : ℝ) :
    Tuple Tensor [PivotFlags nodes width,Mat nodes width,Forms nodes width,Vec width,R0] :=
  .cons p (.cons s (.cons f (.cons (fun u => x (u 0)) (.cons (fun _ => ε) .nil))))

private def gate (i j : Fin n) : ℝ := ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  simp [gate, sub_eq_zero, Fin.ext_iff.symm, apply_ite]

private def zeroFlag (p : ℤ) : ℝ := ((if p = 0 then 1 else 0 : ℤ) : ℝ)

theorem pivotCount_count (root : Fin nodes) (p : Tensor (PivotFlags nodes (a+b)))
    (s : Tensor (Mat nodes (a+b))) (f : Tensor (Forms nodes (a+b)))
    (x : Fin (a+b) → ℝ) (ε : ℝ) (i : Fin (a+b)) :
    ((pivotCount nodes a b cols root).eval (pivotArgs p s f x ε)).get .here (vecCoord i) =
      ∑ ν : Fin nodes, if p (pairCoord ν i) ≠ 0 then 1 else 0 := by
  change (∑ u : Coord [nodes,a+b], (1 - zeroFlag (p u)) * gate i (u 1)) = _
  rw [sumMatrix]
  change (∑ ν : Fin nodes, ∑ j : Fin (a+b), (1 - zeroFlag (p (pairCoord ν j))) * gate i j) = _
  have coeff (q : ℤ) : 1 - zeroFlag q = if q ≠ 0 then 1 else 0 := by
    by_cases eq : q = 0 <;> simp [zeroFlag,eq]
  simp [gate_eq, mul_ite, coeff]

theorem pivotCount_slack (root : Fin nodes) (p : Tensor (PivotFlags nodes (a+b)))
    (s : Tensor (Mat nodes (a+b))) (f : Tensor (Forms nodes (a+b)))
    (x : Fin (a+b) → ℝ) (ε : ℝ) (ν : Fin nodes) (i : Fin (a+b)) :
    ((pivotCount nodes a b cols root).eval (pivotArgs p s f x ε)).get (.next .here) (pairCoord ν i) =
      if p (pairCoord ν i) ≠ 0 then s (pairCoord ν i) else 1 := by
  change (∑ u : Coord [nodes,a+b], ∑ v : Coord [nodes,a+b],
    (zeroFlag (p u) + (1 - zeroFlag (p u)) * s v) * gate ν (u 0) * gate i (u 1) *
      gate ν (v 0) * gate i (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ μ : Fin nodes, ∑ j : Fin (a+b), ∑ ρ : Fin nodes, ∑ k : Fin (a+b),
    (zeroFlag (p (pairCoord μ j)) + (1 - zeroFlag (p (pairCoord μ j))) * s (pairCoord ρ k)) *
      gate ν μ * gate i j * gate ν ρ * gate i k) = _
  simp only [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases eq : p (pairCoord ν i) = 0 <;> simp [zeroFlag,eq]

theorem pivotCount_root (root : Fin nodes) (p : Tensor (PivotFlags nodes (a+b)))
    (s : Tensor (Mat nodes (a+b))) (f : Tensor (Forms nodes (a+b)))
    (x : Fin (a+b) → ℝ) (ε : ℝ) (o : Coord []) :
    ((pivotCount nodes a b cols root).eval (pivotArgs p s f x ε)).get (.next (.next .here)) o =
      (∑ i : Fin (a+b), ∑ j : Fin (a+b), x i * f (formCoord root i j) * x j) + ε := by
  let q := ∑ u : Coord [nodes,a+b,a+b], ∑ v : Coord [a+b], ∑ w : Coord [a+b],
    gate (u 0) root * x (v 0) * f u * x (w 0) * gate (u 1) (v 0) * gate (u 2) (w 0)
  change q + ε + 0 + 0 = _
  simp only [add_zero, add_left_inj, q]
  simp_rw [sumForms,sumVector]
  change (∑ ν : Fin nodes, ∑ i : Fin (a+b), ∑ j : Fin (a+b),
    ∑ k : Fin (a+b), ∑ l : Fin (a+b),
      gate ν root * x k * f (formCoord ν i j) * x l * gate i k * gate j l) = _
  simp [gate_eq, mul_ite, ite_mul, Finset.sum_ite_irrel]

theorem pivotCount_columns (root : Fin nodes) (p : Tensor (PivotFlags nodes (a+b)))
    (s : Tensor (Mat nodes (a+b))) (f : Tensor (Forms nodes (a+b)))
    (x : Fin (a+b) → ℝ) (ε : ℝ) (o : Coord []) :
    ((pivotCount nodes a b cols root).eval (pivotArgs p s f x ε)).get
      (.next (.next (.next .here))) o = (b : ℝ) - (cols : ℝ) + ε := by
  change ((Int.ofNat b - Int.ofNat cols : ℤ) : ℝ) + ε + 0 = _
  simp

end
end AlpogeBuckmaster.Translation.SignedTree
