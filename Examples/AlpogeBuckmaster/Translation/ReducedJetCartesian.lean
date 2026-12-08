import Translation.ReducedJetSmooth
import Translation.ReducedJetMixed
import Translation.VelocityProductCalculus
import Translation.PressureEvaluationDifferential

namespace AlpogeBuckmaster.Translation.ReducedJet
open Breakdown Breakdown.CertCell.GivenShape Filter VelocityProduct
open private line alongLine line_hasDerivAt from Translation.PressureEvaluationDifferential
open scoped Topology
noncomputable section

-- The chart evaluation as a Cartesian function with the query phase fixed.
private def fieldAt (H K : JetSpline) (g : OriginProfile) (a : ℂ) (slope : ℕ → ℝ → ℝ)
    (t x : Space → ℝ) (f : Formula) (z : Space) : ℂ :=
  f.value (decodedInputs H K g a slope (t z) (x z))

private theorem firstAt (H K : JetSpline) (g : OriginProfile) (a : ℂ) (slope : ℕ → ℝ → ℝ)
    {t x : Space → ℝ} {y : Space} (v : Space) (f : Formula)
    (rt : DifferentiableAt ℝ t y) (rx : DifferentiableAt ℝ x y)
    (smooth : SmoothChart H K g (t y) (x y))
    (d : DifferentiableAt ℝ (fieldAt H K g a slope t x f) y)
    (dslope : ∀ n, (Source.slope,n,0) ∈ f.atoms → HasDerivAt (slope n) (slope (n+1) (t y)) (t y)) :
    fderiv ℝ (fieldAt H K g a slope t x f) y v =
      (fderiv ℝ t y v : ℂ)*fieldAt H K g a slope t x (f.partial .radial) y +
      (fderiv ℝ x y v : ℂ)*fieldAt H K g a slope t x (f.partial .height) y := by
  have ht := alongLine rt v
  have hx := alongLine rx v
  have e : line y v 0 = y := by simp [line]
  have s : SmoothChart H K g (t (line y v 0)) (x (line y v 0)) := by rwa [e]
  have hs (n) (h : (Source.slope,n,0) ∈ f.atoms) :
      HasDerivAt (slope n) (slope (n+1) (t (line y v 0))) (t (line y v 0)) := by
    simpa only [e] using dslope n h
  have der := decoded_hasDerivAt H K g a slope ht hx s f hs
  simp only [e] at der
  exact (alongLine d v).unique der

/-- The symbolic chart jet evaluates to the Cartesian directional jet once
the same two chart curves and the moved phase's local derivatives are used. -/
theorem atPoint_formula (H K : JetSpline) (g : OriginProfile) (a : ℂ) (slope : ℕ → ℝ → ℝ)
    {t x : Space → ℝ} {y : Space} (v w : Space) (f : Formula)
    (rt : ContDiffAt ℝ 2 t y) (rx : ContDiffAt ℝ 2 x y)
    (smooth : SmoothChart H K g (t y) (x y))
    (slopeSmooth : ∀ i, (Source.slope,i,0) ∈ f.atoms → ContDiffAt ℝ 2 (slope i) (t y))
    (slopeNear : ∀ᶠ z in 𝓝 y, ∀ n, (Source.slope,n,0) ∈ f.atoms →
      HasDerivAt (slope n) (slope (n+1) (t z)) (t z))
    (slopeDt : ∀ n, (Source.slope,n,0) ∈ (f.partial .radial).atoms →
      HasDerivAt (slope n) (slope (n+1) (t y)) (t y))
    (slopeDx : ∀ n, (Source.slope,n,0) ∈ (f.partial .height).atoms →
      HasDerivAt (slope n) (slope (n+1) (t y)) (t y)) :
    let V := decodedInputs H K g a slope (t y) (x y)
    let T := f.partial .radial
    let X := f.partial .height
    let tv := fderiv ℝ t y v
    let tw := fderiv ℝ t y w
    let xv := fderiv ℝ x y v
    let xw := fderiv ℝ x y w
    let tvw := fderiv ℝ (fun z => fderiv ℝ t z w) y v
    let xvw := fderiv ℝ (fun z => fderiv ℝ x z w) y v
    Jet.atPoint (fieldAt H K g a slope t x f) y v w =
      ⟨f.value V, (tv : ℂ)*T.value V + (xv : ℂ)*X.value V,
        (tw : ℂ)*T.value V + (xw : ℂ)*X.value V,
        ((tv*tw : ℝ):ℂ)*(T.partial .radial).value V +
          ((tv*xw+xv*tw : ℝ):ℂ)*(T.partial .height).value V +
          ((xv*xw : ℝ):ℂ)*(X.partial .height).value V +
          (tvw : ℂ)*T.value V + (xvw : ℂ)*X.value V⟩ := by
  intro V T X tv tw xv xw tvw xvw
  let F := fieldAt H K g a slope t x f
  let P := fieldAt H K g a slope t x T
  let Q := fieldAt H K g a slope t x X
  have hF : ContDiffAt ℝ 2 F y := decoded_contDiffAt H K g a slope y 2 rt rx smooth f slopeSmooth
  have hF' := hF.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hT := rt.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hX := rx.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have first (u : Space) : fderiv ℝ F y u =
      (fderiv ℝ t y u : ℂ)*P y + (fderiv ℝ x y u : ℂ)*Q y :=
    firstAt H K g a slope u f hT hX smooth hF' slopeNear.self_of_nhds
  let fTw := fun z => fderiv ℝ t z w
  let fXw := fun z => fderiv ℝ x z w
  have near : (fun z => fderiv ℝ F z w) =ᶠ[𝓝 y]
      fun z => (fTw z : ℂ)*P z + (fXw z : ℂ)*Q z := by
    filter_upwards [smooth.eventuallyAt rt.continuousAt rx.continuousAt,
      rt.eventually (by norm_num), rx.eventually (by norm_num),
      hF.eventually (by norm_num), slopeNear] with z hz ht hx hf hs
    exact firstAt H K g a slope w f
      (ht.differentiableAt (by norm_num)) (hx.differentiableAt (by norm_num))
      hz (hf.differentiableAt (by norm_num)) hs
  have df {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
      {G : Space → α} (hg : ContDiffAt ℝ 2 G y) :
      DifferentiableAt ℝ (fun z => fderiv ℝ G z w) y :=
    (ContinuousLinearMap.apply ℝ α w).differentiableAt.comp y
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have d1 := alongLine (df rt) v
  have d2 := alongLine (df rx) v
  have DT := alongLine hT v
  have DX := alongLine hX v
  have e : line y v 0 = y := by simp [line]
  have s : SmoothChart H K g (t (line y v 0)) (x (line y v 0)) := by rwa [e]
  have dP : AtomsFollow T (fun b => decodedInputs H K g a slope (t (line y v b)) (x (line y v b))) 0 tv xv :=
    decodedInputs_follow H K g a slope DT DX s T (by simpa only [e] using slopeDt)
  have dQ : AtomsFollow X (fun b => decodedInputs H K g a slope (t (line y v b)) (x (line y v b))) 0 tv xv :=
    decodedInputs_follow H K g a slope DT DX s X (by simpa only [e] using slopeDx)
  have chain := f.directional_hasDerivAt _ d1 d2 dP dQ
  simp only [e] at chain
  have actual := alongLine (df hF) v
  have path : (fun b => fderiv ℝ F (line y v b) w) =ᶠ[𝓝 0]
      fun b => (fTw (line y v b) : ℂ)*P (line y v b) + (fXw (line y v b) : ℂ)*Q (line y v b) := by
    have cont := (line_hasDerivAt y v).continuousAt
    have h := cont.tendsto
    rw [e] at h
    exact h.eventually near
  have mixed := (actual.congr_of_eventuallyEq path.symm).unique chain
  simp only [Jet.atPoint, first, mixed, F, P, Q, fieldAt, V, T, X, tv, tw, xv, xw, tvw, xvw]
  congr 1
  push_cast
  ring

end
end AlpogeBuckmaster.Translation.ReducedJet
