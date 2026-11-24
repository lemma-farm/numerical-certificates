import Translation.ExteriorCoverData

namespace AlpogeBuckmaster.Translation.ExteriorCoverData

open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Breakdown.CertCell.TailBand
open ModeCover
open private modeBoundArgs_eval from Translation.ExteriorCoverData
noncomputable section

attribute [local irreducible] FarField.exteriorCharges FarField.meshOf Region.Mem modeBoundArgs exterior

set_option maxHeartbeats 600000 in
theorem modeBound_of_passes (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) (h : ChargePasses s a w) (ι : ℤ × ℤ) (p : Plane)
    (hp : p ∈ (FarField.meshOf s w).exterior ∩ halfPlane) :
    let mc := FarField.exteriorCharges s w
    let cap := realAt w a.cap
    |mc.curl ι p| ≤ cap ∧ |mc.product ι p| ≤ cap ∧ |mc.gradient ι p| ≤ cap ∧
      mc.gradient ι p * mc.length ι p ≤ cap ∧ mc.gradient ι p * (mc.length ι p)⁻¹ ≤ cap := by
  intro mc cap
  have checks : ∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[]]
      (chargeBounds.eval (chargeBoundsArgs cap mc ι p ε)) := by
    intro ε he
    let query := FarField.planeTests ε p
    have admitted : (exterior s).Mem w query := (exterior_mem s w ε p).2 ⟨he,hp⟩
    have samePremise : (modeBoundCertificate s a).premise = exterior s := rfl
    have admissible : (modeBoundCertificate s a).premise.Mem w query := by
      rw [samePremise]
      exact admitted
    have capPass : Passes (modeBoundCertificate s a) w := h.bounds
    have pass : (modeBoundCertificate s a).conclusion.Mem w query := capPass query admissible
    have sameConclusion : (modeBoundCertificate s a).conclusion =
        ⟨[[],[],[],[],[]], (modeBoundArgs s a).pipeMaps chargeBounds⟩ := rfl
    rw [sameConclusion] at pass
    unfold Region.Mem at pass
    rw [TensorMap.pipeMaps_eval] at pass
    have operands : (modeBoundArgs s a).eval (.cons w query) = chargeBoundsArgs cap mc ι p ε :=
      modeBoundArgs_eval s a w ι ε p
    exact congrArg (fun q => allPositive [[],[],[],[],[]] (chargeBounds.eval q)) operands ▸ pass
  exact (chargeBounds_iff cap mc ι p).1 checks

end
end AlpogeBuckmaster.Translation.ExteriorCoverData
