import Auxiliary.FrameWitness
import Auxiliary.Scalars
import Claims
import Auxiliary.ParameterDomain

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

/-- Unrestricted DSL tests cover exactly the closed parameter domain in the raw
hypothesis, under its radius and scale signs. The proposition can depend on
all the other shared candidate data. -/
theorem forall_project_iff (d : ExtendedCertificateData k)
    (hb : 0 ≤ d.stiffRadius) (hr : ∀ i ∈ d.adjointSet, 0 ≤ d.radius i)
    (hs : ∀ i ∉ d.adjointSet, d.scale i ≠ 0) (P : (Fin k → ℝ) → Prop) :
    (∀ z, P (fun i => ((Parameters.project k).eval
      (Parameters.arguments d.adjointSet d.radius d.scale d.stiffRadius z)).get .here (vecCoord i))) ↔
      ∀ q ∈ d.params, P q := by
  have he := Parameters.range_project d.adjointSet d.radius d.scale hb hr hs
  change Set.range _ = d.params at he
  rw [← he]
  exact Set.forall_mem_range.symm

/-- Install the frame decoded from the finite certificate. This discharges the
frame_unit clause for the updated paper data without a separate matrix hypothesis. -/
theorem frame_unit_from_witness (d : ExtendedCertificateData k) (w : (Frame.certificate k).witness) :
    IsUnit ({d with frame := frameMatrix (Frame.decode w.val 0)} : ExtendedCertificateData k).frame :=
  Frame.decoded_frame_unit w

end AlpogeBuckmaster.Translation
