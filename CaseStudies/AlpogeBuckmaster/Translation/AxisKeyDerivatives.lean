import Translation.MemberFirstJet
import Mathlib.Analysis.Complex.RealDeriv

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape Polynomial
open Breakdown.CellCert.GivenFields (Spline heightRatio weightPoly radialScale heightDeriv)
noncomputable section

/-- The derivative used by the axisymmetric origin correction. At an interior
edge the cubic term gives derivative zero from both sides. -/
theorem originShape_hasDerivAt (whole : Bool) (e t : ℝ) (Q : Polynomial ℝ)
    (hw : whole = true → e = 1) (ht : t < 1) :
    HasDerivAt (originShape whole e Q).eval
      (if whole then Q.eval t + t * Q.derivative.eval t
       else 3*(min t e-e)^2*Q.eval (min t e)+(min t e-e)^3*Q.derivative.eval (min t e)) t := by
  cases whole
  · let tail := 1 + e^3 * Q.eval 0
    have piece (u : ℝ) : HasDerivAt (fun z : ℝ => tail + (z-e)^3 * Q.eval z)
        (3*(u-e)^2*Q.eval u+(u-e)^3*Q.derivative.eval u) u := by
      convert ((((hasDerivAt_id u).sub_const e).pow 3).mul (Q.hasDerivAt u)).const_add tail using 1 <;>
        norm_num [id, Pi.pow_apply]
    have left (z : ℝ) (hz : z ≤ e) : (originShape false e Q).eval z = tail + (z-e)^3 * Q.eval z := by
      simp [originShape, OriginProfile.eval, hz, tail]
    have right (z : ℝ) (hz : e < z) : (originShape false e Q).eval z = tail := by
      simp [originShape, OriginProfile.eval, not_le_of_gt hz, tail]
    rcases lt_trichotomy t e with h|h|h
    · simp only [Bool.false_eq_true, ↓reduceIte, min_eq_left h.le]
      exact (piece t).congr_of_eventuallyEq (Filter.Eventually.mono (eventually_lt_nhds h)
        fun z hz => left z hz.le)
    · subst t
      simp only [Bool.false_eq_true, ↓reduceIte, min_self, sub_self]
      suffices HasDerivAt (originShape false e Q).eval 0 e by simpa using this
      have hl : HasDerivWithinAt (originShape false e Q).eval 0 (Set.Iic e) e :=
        (by simpa using (piece e).hasDerivWithinAt :
          HasDerivWithinAt (fun z : ℝ => tail + (z-e)^3*Q.eval z) 0 (Set.Iic e) e
        ).congr_of_mem (fun z hz => left z (Set.mem_Iic.mp hz)) Set.self_mem_Iic
      have hr : HasDerivWithinAt (originShape false e Q).eval 0 (Set.Ici e) e := by
        refine (hasDerivAt_const e tail).hasDerivWithinAt.congr_of_mem ?_ Set.self_mem_Ici
        intro z hz
        rcases (Set.mem_Ici.mp hz).eq_or_lt with rfl|hz
        · simpa using left e le_rfl
        · exact right z hz
      exact hasDerivWithinAt_univ.mp (by simpa using hl.union hr)
    · simpa [min_eq_right h.le] using (hasDerivAt_const t tail).congr_of_eventuallyEq
        (Filter.Eventually.mono (eventually_gt_nhds h) right)
  · simp only [↓reduceIte]
    have hp : HasDerivAt (fun z : ℝ => 1+z*Q.eval z) (Q.eval t+t*Q.derivative.eval t) t := by
      simpa [id] using (((hasDerivAt_id t).mul (Q.hasDerivAt t)).const_add 1)
    refine hp.congr_of_eventuallyEq (Filter.Eventually.mono (eventually_lt_nhds ht) ?_)
    intro z hz
    exact originShape_eval true e z Q hw hz.le

end
end AlpogeBuckmaster.Translation.ProfileField
