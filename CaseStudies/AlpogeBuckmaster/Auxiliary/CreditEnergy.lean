import Certificate.CreditEnergy
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode
noncomputable section

/-- Bound on the cylindrical energy density per squared test coefficient. -/
def densityCap (tests : ℕ) (inner outer height chargeLower slope harmonic : ℝ) : ℝ :=
  outer / chargeLower * ((tests : ℝ) * slope^2 * (2 + harmonic^2 * height^2 / inner^2))

/-- The uniform energy bound, integrated over the physical rectangular patch. -/
def energyCap (tests : ℕ) (inner outer height chargeLower slope harmonic : ℝ) : ℝ :=
  (outer-inner) * height * densityCap tests inner outer height chargeLower slope harmonic

def energyArgs (A : Tensor (Mat tests tests)) (x : Fin tests → ℝ) (inner outer height lower slope ε : ℝ) :
    Tuple Tensor [Mat tests tests,Vec tests,R0,R0,R0,R0,R0,R0] :=
  .cons A (.cons (fun o => x (o 0)) (.cons (fun _ => inner) (.cons (fun _ => outer)
    (.cons (fun _ => height) (.cons (fun _ => lower) (.cons (fun _ => slope) (.cons (fun _ => ε) .nil)))))))

private def gate (i j : Fin n) : ℝ := ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  simp [gate, sub_eq_zero, Fin.ext_iff.symm, apply_ite]

theorem energyResidual_eval (A : Tensor (Mat tests tests)) (x : Fin tests → ℝ) (harmonic : ℤ)
    (inner outer height lower slope ε : ℝ) (o : Coord []) :
    ((energyResidual tests harmonic).eval (energyArgs A x inner outer height lower slope ε)).get .here o =
      (∑ i : Fin tests, ∑ j : Fin tests, x i * A (pairCoord i j) * x j) -
        energyCap tests inner outer height lower slope harmonic * (∑ i, x i^2) + ε := by
  let K := (outer-inner) * height * (outer / lower * (((tests : ℤ) : ℝ) * slope^2 *
    (2 + (harmonic : ℝ)^2 * height^2 / inner^2)))
  let cap := K + 0 + 0 + 0 + 0 + 0
  let weight := ∑ u : Coord [tests], x (u 0)^2
  let form := ∑ u : Coord [tests], ∑ a : Coord [tests,tests], ∑ v : Coord [tests],
    x (u 0) * A a * x (v 0) * gate (u 0) (a 0) * gate (a 1) (v 0)
  change form - cap * weight + ε + 0 + 0 + 0 + 0 = _
  have formAt : form = ∑ i : Fin tests, ∑ j : Fin tests, x i * A (pairCoord i j) * x j := by
    unfold form
    simp_rw [sumVector, sumMatrix]
    change (∑ i : Fin tests, ∑ j : Fin tests, ∑ k : Fin tests, ∑ l : Fin tests,
      x i * A (pairCoord j k) * x l * gate i j * gate k l) = _
    simp [gate_eq, mul_ite]
  have weightAt : weight = ∑ i, x i^2 := sumVector _
  simp [formAt, weightAt, cap, K, energyCap, densityCap]

end
end AlpogeBuckmaster.Translation.CreditPatch
