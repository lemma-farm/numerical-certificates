import Certificate.AssemblyRowFunctionalNativeFaces
import Auxiliary.TreeGaugeKernel
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode
open CellPolynomials (C0)
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

theorem faceRowContract_eval (c : Tensor (CMat (d+1) (d+1))) (r z : Fin (d+1) → ℝ)
    (s : ℝ) (o : Coord []) :
    ((faceRowContract d).eval (.cons c (.cons (fun u => r (u 0)) (.cons (fun u => z (u 0))
      (.cons (fun _ => s) .nil))))).get .here o =
      ∑ i : Fin (d+1), ∑ j : Fin (d+1), starRingEnd ℂ (c (pairCoord i j)) * ((r i * z j * s : ℝ) : ℂ) := by
  change (∑ u : Coord [d+1,d+1], ∑ a : Coord [d+1], ∑ b : Coord [d+1], ∑ _ : Coord [],
    (⟨(c u).re, -(c u).im⟩ : ℂ) * ((r (a 0) * z (b 0) * s : ℝ) : ℂ) *
      gateC (u 0) (a 0) * gateC (u 1) (b 0)) = _
  simp_rw [sumMatrix, sumVector]
  change (∑ i : Fin (d+1), ∑ j : Fin (d+1), ∑ k : Fin (d+1), ∑ l : Fin (d+1), ∑ _ : Coord [],
    (⟨(c (pairCoord i j)).re, -(c (pairCoord i j)).im⟩ : ℂ) * ((r k * z l * s : ℝ) : ℂ) *
      gateC i k * gateC j l) = _
  simp [Coord, gateC_eq, mul_ite]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyRows
