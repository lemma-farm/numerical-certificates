import Translation.AxisKeyDerivatives

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (Spline heightRatio weightPoly radialScale heightDeriv)
noncomputable section

/-- The stream formula differentiates the corrected stream in both directions
and multiplies the swirl by the same radial weight. -/
theorem axis_reducedComps (P : ShapeParams) (K : FieldKey) (A : KeyAmp) (high : ℕ) (t x : ℝ)
    (hK : K.label.1 = 0) (hA : A.highOrder = high+1)
    (hg : DifferentiableAt ℝ P.origin.eval t)
    (hst : DifferentiableAt ℝ (fun u : ℝ => A.stream.evalHalf u x) t)
    (hsx : DifferentiableAt ℝ (fun u : ℝ => A.stream.evalHalf t u) x) :
    let g := P.origin.eval t
    let dg := deriv P.origin.eval t
    let f := A.stream.evalHalf t x + A.axisCoef * (↑(g*x) : ℂ)
    let ft := deriv (fun u : ℝ => A.stream.evalHalf u x) t + A.axisCoef * (↑(dg*x) : ℂ)
    let fx := deriv (fun u : ℝ => A.stream.evalHalf t u) x + A.axisCoef * (g : ℂ)
    let p : ℝ := t*(1-t)^(high+1)
    let dp : ℝ := (1-t)^(high+1)-(↑(high+1) : ℝ)*t*(1-t)^high
    let slope : ℝ := (K.phaseIndex : ℝ) * phaseSlope P t
    reducedComps P K A t x =
      ![(p : ℂ) * ((↑(2*x) : ℂ) * f - (↑(1-x^2 : ℝ) : ℂ) * fx),
        -((↑(t*(1-t)) : ℂ)*((dp : ℂ)*f+(p : ℂ)*ft)+(⟨2,slope⟩ : ℂ)*(p : ℂ)*f),
        (p : ℂ) * A.swirl.evalHalf t x] := by
  intro g dg f ft fx p dp slope
  have hf : streamValue P A t x = f := add_comm _ _
  have hft : HasDerivAt (fun u : ℝ => streamValue P A u x) ft t := by
    simpa [streamValue, ft, dg, add_comm] using
      ((hg.hasDerivAt.mul_const x).ofReal_comp.const_mul A.axisCoef).fun_add hst.hasDerivAt
  have hfx : HasDerivAt (fun u : ℝ => streamValue P A t u) fx x := by
    have h := ((hasDerivAt_id x).const_mul g).ofReal_comp.const_mul A.axisCoef
    simpa [streamValue, fx, g, id, add_comm] using h.fun_add hsx.hasDerivAt
  have hp : HasDerivAt (weightPoly 1 A.highOrder) (dp : ℂ) t := by
    have h := (hasDerivAt_id t).mul (((hasDerivAt_id t).const_sub 1).pow (high+1))
    convert h.ofReal_comp using 1
    · funext u
      simp [weightPoly, hA, id, Pi.pow_apply]
    · simp [dp, id, Pi.pow_apply, sub_eq_add_neg, add_mul, mul_add]
      ring
  have hx : HasDerivAt polarFactor (↑(-(2*x) : ℝ) : ℂ) x := by
    change HasDerivAt (fun v : ℝ => ((1-v^2 : ℝ) : ℂ)) _ x
    simpa [id, Pi.pow_apply, mul_comm] using
      (((hasDerivAt_id x).pow 2).const_sub 1).ofReal_comp
  have hpv : weightPoly 1 A.highOrder t = (p : ℂ) := by simp [weightPoly, hA, p]
  have complexSlope : (⟨2,slope⟩ : ℂ) = 2 + Complex.I * (slope : ℂ) := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hr := (hp.mul hft).deriv
  have hz := (hx.mul hfx).deriv
  change deriv (fun u : ℝ => weightPoly 1 A.highOrder u * streamValue P A u x) t = _ at hr
  change deriv (fun u : ℝ => polarFactor u * streamValue P A t u) x = _ at hz
  funext i
  rw [reducedComps, ite_eq_left hK]
  fin_cases i
  · change -(weightPoly 1 A.highOrder t *
      heightDeriv (fun u v => polarFactor v * streamValue P A u v) t x) =
      (p : ℂ) * ((↑(2*x) : ℂ) * f - (↑(1-x^2 : ℝ) : ℂ) * fx)
    rw [heightDeriv, hz, hpv, hf]
    simp only [polarFactor]
    push_cast
    ring
  · change -(shiftedScale P K.phaseIndex (fun u v =>
      weightPoly 1 A.highOrder u * streamValue P A u v) t x +
      2 * (weightPoly 1 A.highOrder t * streamValue P A t x)) =
      -((↑(t*(1-t)) : ℂ)*((dp : ℂ)*f+(p : ℂ)*ft)+(⟨2,slope⟩ : ℂ)*(p : ℂ)*f)
    simp only [shiftedScale, radialScale, hr, hpv, hf, complexSlope, slope]
    ring
  · change weightPoly 1 A.highOrder t * A.swirl.evalHalf t x = (p : ℂ) * A.swirl.evalHalf t x
    rw [hpv]

/-- The assembled stream is differentiable along both coordinate lines at
the physical chart point, including spline knots. -/
theorem axis_stream_differentiable (c : Chart) (pre post : List Member) (m : ProfileKey.MeshLayout)
    (high : ℕ) (l j : ℤ) (ht : 2 ≤ m.radialT.order) (hx : 2 ≤ m.radialX.order)
    (w : (certificate c (pre++Member.axis m high l j ht hx::post)).witness) (y : Space) :
    let r := Member.axis m high l j ht hx
    let rs := pre++r::post
    let A := ((givenJets c rs w.val).data r.paperKey).toAmp
    let t := chartCoord (shapeParams c rs w.val) y
    let x := heightRatio y
    DifferentiableAt ℝ (fun u : ℝ => A.stream.evalHalf u x) t ∧
      DifferentiableAt ℝ (fun u : ℝ => A.stream.evalHalf t u) x := by
  intro r rs A t x
  dsimp only [A]
  rw [givenJets_at]
  let W := memberWitness c pre r post w
  let s := layout c m
  obtain ⟨a,_,ha,_⟩ := ProfileKey.axis_mesh_blocks s c.originDegree l j c.wholeOrigin ht hx W
  obtain ⟨d,e⟩ := JetSpline.evalHalf_hasDerivAt _ _ m.radialT_order m.radialX_order a t x
  rw [ha] at d e
  exact ⟨d.differentiableAt,e.differentiableAt⟩

end
end AlpogeBuckmaster.Translation.ProfileField
