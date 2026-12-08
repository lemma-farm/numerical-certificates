import Certificate.TreeGaugeMoments
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.TreeGauge
open NumericalCertificates RealNode
noncomputable section

private def gate (i j : ℕ) : ℝ := ((if (i : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i.val j.val = if i=j then 1 else 0 := by
  simp [gate,sub_eq_zero,Fin.ext_iff.symm,apply_ite]

theorem primitive_eval (coef : Tensor (Mat rows width)) (bound : Tensor (Vec rows))
    (extra : ℕ) (r : Fin rows) :
    ((primitive rows width extra).eval (.cons coef (.cons bound .nil))).get .here (vecCoord r) =
      ∑ j : Fin width, coef (pairCoord r j) * (bound (vecCoord r))^(j.val+extra) / ((j.val+extra : ℕ) : ℝ) := by
  change (∑ p : Coord [rows,width], ∑ q : Coord [rows],
    (coef p * bound q^(((p 1).val : ℤ)+extra).toNat / (((p 1).val : ℤ)+extra : ℤ)) *
      gate r.val (p 0).val * gate r.val (q 0).val) = _
  simp_rw [sumMatrix,sumVector]
  change (∑ i : Fin rows, ∑ j : Fin width, ∑ k : Fin rows,
    (coef (pairCoord i j) * bound (vecCoord k)^((j.val : ℤ)+extra).toNat / ((j.val : ℤ)+extra : ℤ)) *
      gate r.val i.val * gate r.val k.val) = _
  rw [Finset.sum_comm]
  simp [gate_eq,mul_ite]
  apply Finset.sum_congr rfl
  intro j _
  have hn : ((j.val : ℤ)+extra).toNat = j.val+extra := by
    rw [← Int.natCast_add,Int.toNat_natCast]
  rw [hn]

def incidenceArgs (dir : Tensor (Mat classes classes)) (weight : Tensor (Vec classes))
    (inc : Tensor (Mat classes classes)) (ε : ℝ) :
    Tuple Tensor [Mat classes classes,Vec classes,Mat classes classes,R0] :=
  .cons dir (.cons weight (.cons inc (.cons (fun _ => ε) .nil)))

theorem incidence_weight_eval (dir : Tensor (Mat classes classes)) (weight : Tensor (Vec classes))
    (inc : Tensor (Mat classes classes)) (ε : ℝ) (e : Fin classes) :
    ((incidenceChecks classes).eval (incidenceArgs dir weight inc ε)).get .here (vecCoord e) =
      |weight (vecCoord e)| := by
  change (∑ q : Coord [classes], Real.sqrt (weight q^2) * gate e.val (q 0).val) = _
  rw [sumVector]
  change (∑ i : Fin classes, Real.sqrt ((weight (vecCoord i))^2) * gate e.val i.val) = _
  simp [gate_eq,mul_ite,Real.sqrt_sq_eq_abs]

theorem incidence_eq_eval (dir : Tensor (Mat classes classes)) (weight : Tensor (Vec classes))
    (inc : Tensor (Mat classes classes)) (ε : ℝ) (e c : Fin classes) :
    ((incidenceChecks classes).eval (incidenceArgs dir weight inc ε)).get (.next .here) (pairCoord e c) =
      ε - |dir (pairCoord e c) - weight (vecCoord e) * inc (pairCoord e c)| := by
  change (∑ p : Coord [classes,classes], ∑ u : Coord [classes], ∑ q : Coord [classes,classes], ∑ _ : Coord [],
    (ε - Real.sqrt ((dir p - weight u * inc q)^2)) * gate e.val (p 0).val * gate c.val (p 1).val *
      gate e.val (u 0).val * gate e.val (q 0).val * gate c.val (q 1).val) = _
  have sum_empty (x : ℝ) : (∑ _ : Coord [], x) = x := by simp [Coord]
  simp_rw [sum_empty]
  simp_rw [sumMatrix,sumVector]
  change (∑ i : Fin classes, ∑ j : Fin classes, ∑ h : Fin classes, ∑ l : Fin classes, ∑ m : Fin classes,
    (ε - Real.sqrt ((dir (pairCoord i j) - weight (vecCoord h) * inc (pairCoord l m))^2)) *
      gate e.val i.val * gate c.val j.val * gate e.val h.val * gate e.val l.val * gate c.val m.val) = _
  simp [gate_eq,mul_ite,Real.sqrt_sq_eq_abs]

def coverArgs (dir : Tensor (Mat rows classes)) (unit : Tensor (Vec rows)) (ε : ℝ) :
    Tuple Tensor [Mat rows classes,Vec rows,R0] :=
  .cons dir (.cons unit (.cons (fun _ => ε) .nil))

theorem cover_eval (dir : Tensor (Mat rows classes)) (unit : Tensor (Vec rows)) (ε : ℝ) (r : Fin rows) :
    ((coverChecks rows classes).eval (coverArgs dir unit ε)).get .here (vecCoord r) =
      ε - |(∑ c : Fin classes, dir (pairCoord r c)) - unit (vecCoord r)| := by
  let total (o : Coord [rows]) : ℝ :=
    ∑ p : Coord [rows,classes], dir p * gate (o 0).val (p 0).val
  have total_at (r : Fin rows) : total (vecCoord r) = ∑ c : Fin classes, dir (pairCoord r c) := by
    unfold total
    rw [sumMatrix]
    change (∑ i : Fin rows, ∑ j : Fin classes, dir (pairCoord i j) * gate r.val i.val) = _
    rw [show (∑ i : Fin rows, ∑ j : Fin classes, dir (pairCoord i j) * gate r.val i.val) =
        ∑ j : Fin classes, ∑ i : Fin rows, dir (pairCoord i j) * gate r.val i.val from Finset.sum_comm]
    simp [gate_eq,mul_ite]
  change (∑ i : Coord [rows], ∑ j : Coord [rows], ∑ _ : Coord [],
    (ε - Real.sqrt ((total i - unit j)^2)) * gate r.val (i 0).val * gate r.val (j 0).val) = _
  have sum_empty (x : ℝ) : (∑ _ : Coord [], x) = x := by simp [Coord]
  simp_rw [sum_empty]
  simp_rw [sumVector]
  change (∑ i : Fin rows, ∑ j : Fin rows,
    (ε - Real.sqrt ((total (vecCoord i) - unit (vecCoord j))^2)) * gate r.val i.val * gate r.val j.val) = _
  simp [gate_eq,mul_ite,Real.sqrt_sq_eq_abs,total_at]

/-- A residual of the form ε - |a-b| checks exact equality. -/
theorem eq_of_abs_slack {a b : ℝ} (test : ∀ ε : ℝ, 0 < ε → 0 < ε - |a-b|) : a = b := by
  by_contra h
  exact (lt_irrefl 0) (by simpa using test |a-b| (abs_pos.mpr (sub_ne_zero.mpr h)))

end
end AlpogeBuckmaster.Translation.TreeGauge
