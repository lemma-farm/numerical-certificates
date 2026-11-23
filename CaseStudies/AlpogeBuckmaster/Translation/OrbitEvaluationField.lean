import Translation.OrbitEvaluationTensor
import Translation.AxisKey
import Translation.NonaxisKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
noncomputable section

/-- The packed field evaluator equals the paper's shape field, given the
paper's conjugation and flip identities for the decoded model. -/
theorem evaluate_shapeInfoField (c : Chart) (rs : List Member)
    (w : (certificate c rs).witness) (q : Tensor (Vec c.parameters))
    (σ : ℝ) (y : Space) (i : Fin 3) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    (∀ k ∈ D.keys, ∀ x, keyVector P k.negKey (D.amp k.negKey) σ x i =
      starRingEnd ℂ (keyVector P k (D.amp k) σ x i)) →
    (∀ k ∈ D.keys, ∀ x, keyVector P k.flipKey (D.amp k.flipKey) σ (flipPoint x) i =
      (frameSign i : ℂ) * keyVector P k (D.amp k) σ x i) →
    ((evaluate c rs).eval
      (.cons w.val (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
        (vecCoord i) = shapeInfoField P D σ y i := by
  intro P D conj flip
  refine evaluate_shapeInfoField_of_representatives c rs w q P σ y i ?_ ?_ ?_
  · intro pre r post e x
    subst rs
    have h : r.paperKey ∈ (givenJets c (pre++r::post) w.val).keys := by
      simp [givenJets_keys]
    rw [model_amp_repr _ _ h]
    cases r with
    | nonaxis g k hm hr hp =>
      exact nonaxis_evaluate c pre post g k hm hr hp w q σ x i
    | axis g high l j ht hx =>
      have eq := axisEvaluate_member c pre post g high l j ht hx w q σ x
      exact congrArg (fun t : Tuple Tensor [ProfileKey.C3] => t.get .here (vecCoord i)) eq
  · intro k hk
    simpa using congrArg Complex.re (conj k hk y)
  · intro k hk
    have h := congrArg Complex.re (flip k hk (flipPoint y))
    rw [flipPoint_involutive y] at h
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h

end
end AlpogeBuckmaster.Translation.ProfileField
