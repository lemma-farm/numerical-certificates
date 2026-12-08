import Certificate.CoefficientEnclosureChecks
import Auxiliary.ModeCover

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure

open Breakdown.CertCell Breakdown.CertCell.TailBand NumericalCertificates
open ModeCover (scalarArgs weak_strict_args)

def floorArgs (a : ModeCoefficients) (p : ℝ × ℝ) (floor ε : ℝ) :=
  scalarArgs [floor,a.hess,a.curlHess,a.curl,a.strain,a.velocity,p.1,p.2,ε]

def pointFloorArgs (a : PointCoef) (p : ℝ × ℝ) (floor ε : ℝ) :=
  floorArgs ⟨a.hess,a.curlGrad,a.curl,a.grad,a.vel⟩ p floor ε

private theorem floorTest_eval (a : ModeCoefficients) (p : ℝ × ℝ) (floor ε : ℝ) :
    floorTest.eval (floorArgs a p floor ε) = scalarArgs
      (([floor+a.hess,floor+a.curlHess,floor+a.curl,floor+a.strain,
        floor+(p.1^2+p.2^2)*a.velocity] : List ℝ).map (ε + ·)) := by
  change scalarArgs [
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+(floor+a.hess)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+(floor+a.curlHess)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+(floor+a.curl)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+(floor+a.strain)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (ε+(floor+(p.1^2+p.2^2)*a.velocity))] = _
  congr 1
  simp [Coord]

theorem floorTest_iff (a : ModeCoefficients) (p : ℝ × ℝ) (floor : ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[]] (floorTest.eval (floorArgs a p floor ε))) ↔
      -floor ≤ a.hess ∧ -floor ≤ a.curlHess ∧ -floor ≤ a.curl ∧ -floor ≤ a.strain ∧
        -floor ≤ (p.1 ^ 2 + p.2 ^ 2) * a.velocity := by
  simp only [floorTest_eval]
  refine (weak_strict_args [floor+a.hess,floor+a.curlHess,floor+a.curl,floor+a.strain,
      floor+(p.1^2+p.2^2)*a.velocity] []).trans ?_
  simp [neg_le_iff_add_nonneg']

def resolvedArgs (lo a : ModeCoefficients) (ε : ℝ) :=
  scalarArgs [lo.hess,lo.curlHess,lo.curl,lo.strain,lo.velocity,
    a.hess,a.curlHess,a.curl,a.strain,a.velocity,ε]

private theorem resolvedTest_eval (lo a : ModeCoefficients) (ε : ℝ) :
    resolvedTest.eval (resolvedArgs lo a ε) = scalarArgs
      (([a.hess-lo.hess,a.curlHess-lo.curlHess,a.curl-lo.curl,a.strain-lo.strain,
        a.velocity-lo.velocity] : List ℝ).map (ε + ·)) := by
  change scalarArgs [
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+(a.hess-lo.hess)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+(a.curlHess-lo.curlHess)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+(a.curl-lo.curl)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+(a.strain-lo.strain)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+(a.velocity-lo.velocity))] = _
  congr 1
  simp [Coord]

theorem resolvedTest_iff (lo a : ModeCoefficients) :
    (∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[]] (resolvedTest.eval (resolvedArgs lo a ε))) ↔
      lo.hess ≤ a.hess ∧ lo.curlHess ≤ a.curlHess ∧ lo.curl ≤ a.curl ∧
        lo.strain ≤ a.strain ∧ lo.velocity ≤ a.velocity := by
  simp only [resolvedTest_eval]
  refine (weak_strict_args [a.hess-lo.hess,a.curlHess-lo.curlHess,a.curl-lo.curl,
    a.strain-lo.strain,a.velocity-lo.velocity] []).trans ?_
  simp [sub_nonneg]

end AlpogeBuckmaster.Translation.CoefficientEnclosure
