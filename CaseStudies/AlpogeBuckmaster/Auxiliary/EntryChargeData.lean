import Certificate.EntryChargeData
import Auxiliary.ModeCover

namespace AlpogeBuckmaster.Translation.EntryChargeData
open NumericalCertificates RealNode ModeCover
noncomputable section

def stretchFloor (resolved : Bool) : ℝ := if resolved then 0 else Real.sqrt (7/2)

private theorem boundResiduals_eval (resolved : Bool) (cap value len stretch ε : ℝ) :
    (boundResiduals resolved).eval (scalarArgs [cap,value,len,stretch,ε]) =
      scalarArgs (([cap-|value|, len-cap⁻¹, cap-|stretch|, stretch-stretchFloor resolved] : List ℝ).map
        (ε + ·) ++ [cap]) := by
  cases resolved with
  | false =>
    change scalarArgs [
      ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε + (cap - Real.sqrt (value^2))),
      ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε + (len - 1/cap)),
      ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε + (cap - Real.sqrt (stretch^2))),
      ∑ _ : Coord [], ∑ _ : Coord [], (ε + (stretch - Real.sqrt (7/2))),
      cap] = _
    congr 1
    simp [Coord, Real.sqrt_sq_eq_abs, one_div, stretchFloor]
  | true =>
    change scalarArgs [
      ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε + (cap - Real.sqrt (value^2))),
      ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε + (len - 1/cap)),
      ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε + (cap - Real.sqrt (stretch^2))),
      ∑ _ : Coord [], ∑ _ : Coord [], (ε + (stretch - 0)),
      cap] = _
    congr 1
    simp [Coord, Real.sqrt_sq_eq_abs, one_div, stretchFloor]

theorem boundResiduals_iff (resolved : Bool) (cap value len stretch : ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[]]
      ((boundResiduals resolved).eval (scalarArgs [cap,value,len,stretch,ε]))) ↔
      |value| ≤ cap ∧ cap⁻¹ ≤ len ∧ |stretch| ≤ cap ∧ stretchFloor resolved ≤ stretch ∧ 0 < cap := by
  simp only [boundResiduals_eval]
  refine (weak_strict_args [cap-|value|,len-cap⁻¹,cap-|stretch|,stretch-stretchFloor resolved] [cap]).trans ?_
  simp [sub_nonneg, and_assoc]

private theorem modeResiduals_eval (len defaultLength product gradient ε : ℝ) :
    modeResiduals.eval (scalarArgs [len,defaultLength,product,gradient,ε]) =
      scalarArgs (([-|len-defaultLength|, product, gradient] : List ℝ).map (ε + ·)) := by
  change scalarArgs [
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε - Real.sqrt ((len-defaultLength)^2)),
    ∑ _ : Coord [], ∑ _ : Coord [], (ε + product),
    ∑ _ : Coord [], ∑ _ : Coord [], (ε + gradient)] = _
  congr 1
  simp [Coord, Real.sqrt_sq_eq_abs, sub_eq_add_neg]

theorem modeResiduals_iff (len defaultLength product gradient : ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[],[],[]]
      (modeResiduals.eval (scalarArgs [len,defaultLength,product,gradient,ε]))) ↔
    len = defaultLength ∧ 0 ≤ product ∧ 0 ≤ gradient := by
  simp only [modeResiduals_eval]
  refine (weak_strict_args [-|len-defaultLength|,product,gradient] []).trans ?_
  have eq : 0 ≤ -|len-defaultLength| ↔ len = defaultLength := by
    rw [neg_nonneg, ← abs_eq_zero.trans sub_eq_zero]
    exact ⟨fun h => le_antisymm h (abs_nonneg _), fun h => h.le⟩
  simp [eq]

end
end AlpogeBuckmaster.Translation.EntryChargeData
