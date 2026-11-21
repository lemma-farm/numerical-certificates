import Claims
import Translation.Scalars

namespace AlpogeBuckmaster.Translation
open NumericalCertificates Breakdown

/-- The DSL checks exactly these two fields on the decoded data of a single candidate. -/
theorem strictBounds_at (s : Inputs) :
    allPositive [[], []] (strictBounds.eval (inputs s.D.cert.transferLoss
      s.D.cert.coerciveTotal s.D.cert.weight s.D.cert.supBound)) ↔
    s.D.cert.transferLoss < 1 ∧
      2 * s.D.cert.coerciveTotal * supBoundFactor s.D.cert.weight * s.D.cert.supBound < 1 :=
  strictBounds_iff _ _ _ _

theorem strictBounds_of_passes (s : Inputs) (h : Passes s) :
    allPositive [[], []] (strictBounds.eval (inputs s.D.cert.transferLoss
      s.D.cert.coerciveTotal s.D.cert.weight s.D.cert.supBound)) :=
  (strictBounds_at s).2 ⟨h.certificate.transfer_lt, h.certificate.small_first⟩

end AlpogeBuckmaster.Translation
