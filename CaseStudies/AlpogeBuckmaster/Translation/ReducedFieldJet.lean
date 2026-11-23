import Translation.ReducedJetCartesian
import Translation.ReducedKeyComponents
import Translation.ReducedMemberSlope
import Translation.ReducedJetBudget
import Translation.CartesianChartHess
import Translation.VelocityKeyProduct

namespace AlpogeBuckmaster.Translation.ReducedJet
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio)
open ProfileField VelocityProduct PressureShape Filter
open private fieldAt from Translation.ReducedJetCartesian
open scoped Topology
noncomputable section

def chartAt (P : ShapeParams) (y v w : Space) (f : Formula) (V : AtomValues) : Jet ℂ :=
  let tv := radialChartDirectional P y v
  let xv := heightChartDirectional y v
  let tw := radialChartDirectional P y w
  let xw := heightChartDirectional y w
  let tvw := ProfileKey.radialChartMixed P y v w
  let xvw := ProfileKey.heightChartMixed y v w
  let t := f.partial .radial
  let x := f.partial .height
  ⟨f.value V, (tv : ℂ)*t.value V+(xv : ℂ)*x.value V, (tw : ℂ)*t.value V+(xw : ℂ)*x.value V,
    ((tv*tw : ℝ):ℂ)*(t.partial .radial).value V +
      ((tv*xw+xv*tw : ℝ):ℂ)*(t.partial .height).value V +
      ((xv*xw : ℝ):ℂ)*(x.partial .height).value V +
      (tvw : ℂ)*t.value V+(xvw : ℂ)*x.value V⟩

private theorem sameJet {f g : Space → ℂ} {y : Space} (v w : Space) (h : f =ᶠ[𝓝 y] g) :
    Jet.atPoint f y v w = Jet.atPoint g y v w := by
  have df : (fun z => fderiv ℝ f z w) =ᶠ[𝓝 y] fun z => fderiv ℝ g z w :=
    h.eventuallyEq_nhds.mono fun z hz => congrArg (fun D : Space →L[ℝ] ℂ => D w) hz.fderiv_eq
  simp only [Jet.atPoint,h.self_of_nhds,h.fderiv_eq,df.fderiv_eq]

theorem chart_inside (P : ShapeParams) (hL : 0 < P.chartLength) {y : Space} (off : y ≠ 0) :
    chartCoord P y ∈ Set.Ioo 0 1 := by
  have r := norm_pos_iff.mpr off
  exact ⟨div_pos r (add_pos r hL), (div_lt_one (add_pos r hL)).mpr (lt_add_of_pos_right _ hL)⟩

/-- The chart formulas produce the actual Cartesian reduced-field jets on
open cells. The moved phase is supplied by the same packed field header. -/
theorem reducedField_jet (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (κ : FieldKey) (A : KeyAmp) (H K : JetSpline)
    (y v u : Space) (f : Formula) (off : y ≠ 0)
    (i : Fin 3) (budget : AtomBudget (fun _ => True) 0 f)
    (agree : ∀ t x, t ∈ Set.Ioo 0 1 →
      let P := movedShapeParams c rs w.val q
      let s := slopeAt c rs w.val q κ.phaseIndex
      SmoothChart H K P.origin t x →
      f.value (decodedInputs H K P.origin A.axisCoef s t x) = reducedComps P κ A t x i)
    (smooth : let P := movedShapeParams c rs w.val q
      SmoothChart H K P.origin (chartCoord P y) (heightRatio y)) :
    let P := movedShapeParams c rs w.val q
    let s := slopeAt c rs w.val q κ.phaseIndex
    let F := reducedField P κ A i
    ContDiffAt ℝ 2 F y ∧ Jet.atPoint F y v u = chartAt P y v u f
      (decodedInputs H K P.origin A.axisCoef s (chartCoord P y) (heightRatio y)) := by
  intro P s F
  have hL : 0 < P.chartLength := (shapeParams_valid c rs w).chartLength_pos
  let t := chartCoord P
  let x := heightRatio
  have ct : ContDiffAt ℝ 2 t y := ProfileKey.contDiffAt_chartCoord P hL off
  have cx : ContDiffAt ℝ 2 x y := ProfileKey.contDiffAt_heightRatio off
  have ht : t y ∈ Set.Ioo 0 1 := chart_inside P hL off
  have next : ∀ᶠ z in 𝓝 y, t z ∈ Set.Ioo 0 1 :=
    ct.continuousAt.tendsto.eventually (Ioo_mem_nhds ht.1 ht.2)
  have compatible : (fieldAt H K P.origin A.axisCoef s t x f) =ᶠ[𝓝 y] F := by
    filter_upwards [smooth.eventuallyAt ct.continuousAt cx.continuousAt,next] with z hz ht
    exact agree _ _ ht hz
  have slopeSmooth (j : ℕ) (e : (Source.slope,j,0) ∈ f.atoms) :
      ContDiffAt ℝ 2 (s j) (t y) := by
    have ji := (budget .slope j 0 e).2 rfl
    have e : j = 0 := by omega
    subst j
    exact slopeAt_contDiffAt c rs w q _ _ ht
  have slopeNear : ∀ᶠ z in 𝓝 y, ∀ j, (Source.slope,j,0) ∈ f.atoms →
      HasDerivAt (s j) (s (j+1) (t z)) (t z) := by
    filter_upwards [next] with z hz j hj
    exact slopeAt_hasDerivAt c rs w q _ j
      (((budget .slope j 0 hj).2 rfl).trans (by decide)) _ hz
  have ds (a : Axis) (j : ℕ) (e : (Source.slope,j,0) ∈ (f.partial a).atoms) :
      HasDerivAt (s j) (s (j+1) (t y)) (t y) :=
    slopeAt_hasDerivAt c rs w q _ j ((budget.derive a .slope j 0 e).2 rfl) _ ht
  have sc := decoded_contDiffAt H K P.origin A.axisCoef s y 2 ct cx smooth f slopeSmooth
  refine ⟨sc.congr_of_eventuallyEq compatible.symm, (sameJet v u compatible.symm).trans ?_⟩
  have formula := atPoint_formula H K P.origin A.axisCoef s v u f ct cx smooth slopeSmooth slopeNear (ds .radial) (ds .height)
  simpa only [chartAt,t,x, fderiv_chartCoord_apply P y v hL off, fderiv_chartCoord_apply P y u hL off,
    fderiv_heightRatio_apply y v off, fderiv_heightRatio_apply y u off,
    ProfileKey.fderiv_chartCoord_mixed_apply P y v u hL off,
    ProfileKey.fderiv_heightRatio_mixed_apply y v u off] using formula

end
end AlpogeBuckmaster.Translation.ReducedJet
