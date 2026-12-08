import Certificate.AdjointEnclosureRadial
import Auxiliary.ShiftPoints

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates RealNode ShiftEnclosure
noncomputable section

def radialTestArgs (knots heights : Tensor (Vec (m+2))) (size l2 : ℝ)
    (y value : Space3) (ε : ℝ) : Tuple Tensor [Vec (m+2),Vec (m+2),R0,R0,Vec 3,Vec 3,R0] :=
  .cons knots (.cons heights (.cons (fun _ => size) (.cons (fun _ => l2)
    (.cons (vectorTensor y) (.cons (vectorTensor value) (.cons (fun _ => ε) .nil))))))

theorem radial_heights_eval (m p : ℕ) (knots heights : Tensor (Vec (m+2))) (size l2 : ℝ)
    (y value : Space3) (ε : ℝ) (i : Fin (m+2)) :
    ((radialChecks m p).eval (radialTestArgs knots heights size l2 y value ε)).get .here (vecCoord i) =
      heights (vecCoord i)+ε := by
  let gate (j : Fin (m+2)) := ((if (i.val : ℤ)-j.val=0 then 1 else 0 : ℤ) : ℝ)
  have select (j : Fin (m+2)) : gate j = if i=j then 1 else 0 := by
    simp [gate, sub_eq_zero, Fin.ext_iff, apply_ite]
  change (∑ a : Coord [m+2], ∑ _ : Coord [], (heights a+ε)*gate (a 0)) = _
  rw [sumVector]
  change (∑ j : Fin (m+2), ∑ _ : Coord [], (heights (vecCoord j)+ε)*gate j) = _
  simp [Coord, select, mul_ite]

private theorem scalar_budget (cost : Tensor R0) (cap ε : ℝ) (o : Coord []) :
    (∑ _ : Coord [], ∑ u : Coord [], ∑ _ : Coord [], (cap - cost u + ε)) = cap - cost o + ε := by
  have coord_eq (u : Coord []) : u = o := funext fun i => Fin.elim0 i
  simp only [coord_eq]
  simp [Coord]

theorem radial_budget_eval (m p : ℕ) (knots heights : Tensor (Vec (m+2))) (size l2 : ℝ)
    (y value : Space3) (ε : ℝ) (o : Coord []) :
    ((radialChecks m p).eval (radialTestArgs knots heights size l2 y value ε)).get (.next .here) o =
      size^p - (mass m p (.next .here) .here).eval (.cons heights (.cons knots .nil)) o + ε := by
  exact scalar_budget ((mass m p (.next .here) .here).eval (.cons heights (.cons knots .nil))) (size^p) ε o

private def squareNorm (x : Space3) : Tensor R0 :=
  (normSq (.here : Slot [Vec 3] _)).eval (.cons (vectorTensor x) .nil)

private theorem sqrt_squareNorm (x : Space3) (o : Coord []) : Real.sqrt (squareNorm x o) = ‖x‖ := by
  rw [squareNorm, normSq_eval _ _ x (fun _ => rfl), Real.sqrt_sq (norm_nonneg _)]

theorem radial_pointwise_eval (m p : ℕ) (knots heights : Tensor (Vec (m+2))) (size l2 : ℝ)
    (y value : Space3) (ε : ℝ) (o : Coord []) :
    ((radialChecks m p).eval (radialTestArgs knots heights size l2 y value ε)).get (.next (.next .here)) o =
      radialEnvelope (m+1) (vectorEntry knots) (vectorEntry heights) ‖y‖ - ‖value‖ + ε := by
  let radius : Tensor R0 := fun _ => ∑ u : Coord [], Real.sqrt (squareNorm y u)
  let env : Tuple Tensor [R0,Vec (m+2),Vec (m+2)] := .cons radius (.cons heights (.cons knots .nil))
  let atRadius := (envelope m (.next .here) (.next (.next .here)) .here).eval env
  have radialEval (u : Coord []) : atRadius u =
      radialEnvelope (m+1) (vectorEntry knots) (vectorEntry heights) ‖y‖ := by
    apply envelope_eval
    · intro i
      change knots (vecCoord i) = vectorEntry knots i
      rw [vectorEntry, dite_eq_left i.isLt]
    · intro i
      change heights (vecCoord i) = vectorEntry heights i
      rw [vectorEntry, dite_eq_left i.isLt]
    · intro v
      change radius v = ‖y‖
      simp [radius, sqrt_squareNorm, Coord]
  change (∑ a : Coord [], ∑ u : Coord [], ∑ _ : Coord [],
    (atRadius a - Real.sqrt (squareNorm value u) + ε)) = _
  simp [radialEval, sqrt_squareNorm, Coord]

theorem radial_l2_sign_eval (m p : ℕ) (knots heights : Tensor (Vec (m+2))) (size l2 : ℝ)
    (y value : Space3) (ε : ℝ) (o : Coord []) :
    ((radialChecks m p).eval (radialTestArgs knots heights size l2 y value ε)).get
      (.next (.next (.next .here))) o = l2 + ε := by
  change (∑ _ : Coord [], ∑ _ : Coord [], (l2 + ε)) = _
  simp [Coord]

theorem radial_l2_budget_eval (m p : ℕ) (knots heights : Tensor (Vec (m+2))) (size l2 : ℝ)
    (y value : Space3) (ε : ℝ) (o : Coord []) :
    ((radialChecks m p).eval (radialTestArgs knots heights size l2 y value ε)).get
      (.next (.next (.next (.next .here)))) o =
      l2^2 - (mass m 2 (.next .here) .here).eval (.cons heights (.cons knots .nil)) o + ε := by
  exact scalar_budget ((mass m 2 (.next .here) .here).eval (.cons heights (.cons knots .nil))) (l2^2) ε o

end
end AlpogeBuckmaster.Translation.AdjointEnclosure
