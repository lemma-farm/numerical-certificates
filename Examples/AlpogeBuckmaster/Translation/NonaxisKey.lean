import Translation.MemberFirstJet
import Translation.ProfileAngle
import Translation.MovedKeyPhase
import Translation.CartesianKey

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode
open Breakdown.CertCell (labelAzimuth)
open Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (weightPoly radialScale heightDeriv)
open private reduced from Certificate.ProfileKey
noncomputable section

private def weightSlope (k : Key) (t : ℝ) : ℝ :=
  ((k.extraLow + 2 : ℕ) : ℝ) * t^(k.extraLow+1) * (1-t)^(k.extraHigh+1) -
    ((k.extraHigh + 1 : ℕ) : ℝ) * t^(k.extraLow+2) * (1-t)^k.extraHigh

private theorem weight_hasDerivAt (k : Key) (t : ℝ) :
    HasDerivAt (weightPoly (k.extraLow+2) (k.extraHigh+1)) (weightSlope k t : ℂ) t := by
  have h := ((hasDerivAt_id t).fun_pow (k.extraLow+2)).mul
    (((hasDerivAt_id t).const_sub 1).fun_pow (k.extraHigh+1))
  convert h.ofReal_comp using 1
  · rfl
  · simp only [weightSlope, Nat.add_sub_cancel, show k.extraLow+2-1 = k.extraLow+1 by omega,
      id_eq, mul_one, mul_neg, ← sub_eq_add_neg, Complex.ofReal_inj]
    ring

private theorem axis_hasDerivAt (x : ℝ) :
    HasDerivAt (fun u : ℝ => polarFactor u * axisFactor u)
      ((-6*x*(1-x^2)^2 : ℝ) : ℂ) x := by
  have h := (((hasDerivAt_id x).fun_pow 2).const_sub 1).fun_pow 3
  convert h.ofReal_comp using 1
  · funext u
    simp only [polarFactor, axisFactor, id_eq, ← Complex.ofReal_mul]
    congr 1
    ring
  · norm_num
    ring

private theorem reduced_eval (k : Key) (rad pol : Tensor C3) (phase : Tensor C0)
    (h t x : ℝ) (y : Tensor (Vec 3)) (r : Tensor R0) :
    let W := t^(k.extraLow+2)*(1-t)^(k.extraHigh+1)
    let B := 1-x^2
    let ur := rad (vecCoord 0) * ((W*B^2 : ℝ) : ℂ)
    let up := pol (vecCoord 0) * ((W*B^2 : ℝ) : ℂ)
    let rt := rad (vecCoord 0) * ((t*(1-t)*B^2*weightSlope k t : ℝ) : ℂ) +
      rad (vecCoord 1) * ((t*(1-t)*B^2*W : ℝ) : ℂ)
    let px := pol (vecCoord 2) * ((W*B^3 : ℝ) : ℂ) -
      pol (vecCoord 0) * ((W*6*x*B^2 : ℝ) : ℂ)
    let az := (Complex.I / (((azimuthOrder : ℤ)*k.azimuth : ℤ) : ℂ)) *
      (rt + (2 + Complex.I * (h : ℂ))*ur - px)
    (reduced k).eval (.cons rad (.cons pol (.cons phase (.cons (fun _ => h)
      (.cons (fun _ => t) (.cons (fun _ => x) (.cons y (.cons r .nil)))))))) =
      .cons (fun _ => ur) (.cons (fun _ => up) (.cons (fun _ => az) (.cons phase
        (.cons (fun _ => x) (.cons y (.cons r .nil)))))) := by
  intro W B ur up rt px az
  let gate (j : Coord [3]) (i : ℤ) : ℝ :=
    ((if ((j 0).val : ℤ)-i=0 then 1 else 0 : ℤ) : ℝ)
  let u (v : Tensor C3) : ℂ := ∑ j : Coord [3], ∑ _ : Coord [], ∑ _ : Coord [],
    v j * ((gate j 0*W*B^2 : ℝ) : ℂ)
  let dt : ℂ := ∑ j : Coord [3], ∑ _ : Coord [], ∑ _ : Coord [],
    rad j * ((t*(1-t)*B^2*(gate j 0*weightSlope k t + gate j 1*W) : ℝ) : ℂ)
  let dx : ℂ := ∑ j : Coord [3], ∑ _ : Coord [], ∑ _ : Coord [],
    pol j * ((W*(gate j 2*B^3-gate j 0*6*x*B^2) : ℝ) : ℂ)
  let a : ℂ := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (⟨0,1 / (((azimuthOrder : ℤ)*k.azimuth : ℤ) : ℝ)⟩ : ℂ) *
      (dt + (⟨2,h⟩ : ℂ)*u rad - dx)
  change Tuple.cons (F := Tensor) (a := C0) (fun _ => u rad)
    (.cons (a := C0) (fun _ => u pol) (.cons (a := C0) (fun _ => a)
      (.cons phase (.cons (a := R0) (fun _ => x) (.cons y (.cons r .nil)))))) = _
  have sel (v : Tensor C3) : u v = v (vecCoord 0) * ((W*B^2 : ℝ) : ℂ) := by
    unfold u
    rw [sumVector, Fin.sum_univ_three]
    norm_num [gate,vecCoord,Coord]
  have radial : dt = rt := by
    unfold dt
    rw [sumVector, Fin.sum_univ_three]
    norm_num [gate,vecCoord,Coord,rt]
  have polar : dx = px := by
    unfold dx
    rw [sumVector, Fin.sum_univ_three]
    norm_num [gate,vecCoord,Coord,px]
    ring
  have comp : a = az := by
    have factor (n : ℝ) : (⟨0,1/n⟩ : ℂ) = Complex.I / (n : ℂ) := by
      exact Complex.ext (by simp only [Complex.div_ofReal_re,Complex.I_re,zero_div])
        (by simp only [Complex.div_ofReal_im,Complex.I_im])
    have pair : (⟨2,h⟩ : ℂ) = 2 + Complex.I * (h : ℂ) := by
      apply Complex.ext <;> simp
    have single (z : ℂ) : (∑ _ : Coord [], z) = z := by simp [Coord]
    simp only [a, single, factor, pair, radial, polar, sel, az, ur, Complex.ofReal_intCast]
  rw [sel,sel,comp]


/-- The contracted radial and polar jets are the paper's weighted reduced
components, with the product derivatives evaluated at the same chart point. -/
private theorem reduced_nonaxis (k : Key) (hm : k.azimuth ≠ 0) (P : ShapeParams)
    (order : P.azimuthOrder = azimuthOrder) (A : KeyAmp)
    (low : A.lowOrder = k.extraLow+2) (high : A.highOrder = k.extraHigh+1)
    (t x : ℝ) (rad pol : Tensor C3) (phase : Tensor C0) (y : Tensor (Vec 3)) (r : Tensor R0)
    (hr : rad (vecCoord 0) = A.radial.evalHalf t x)
    (hp : pol (vecCoord 0) = A.polar.evalHalf t x)
    (hrt : HasDerivAt (fun u : ℝ => A.radial.evalHalf u x) (rad (vecCoord 1)) t)
    (hpx : HasDerivAt (fun u : ℝ => A.polar.evalHalf t u) (pol (vecCoord 2)) x) :
    let K : FieldKey := ⟨(k.azimuth,k.timeLabel),k.phaseIndex⟩
    let v := reducedComps P K A t x
    (reduced k).eval (.cons rad (.cons pol (.cons phase
      (.cons (fun _ => (k.phaseIndex : ℝ)*phaseSlope P t)
        (.cons (fun _ => t) (.cons (fun _ => x) (.cons y (.cons r .nil)))))))) =
      .cons (fun _ => v 0) (.cons (fun _ => v 1) (.cons (fun _ => v 2) (.cons phase
        (.cons (fun _ => x) (.cons y (.cons r .nil)))))) := by
  intro K v
  rw [reduced_eval]
  let W := weightPoly (k.extraLow+2) (k.extraHigh+1)
  let ur (a b : ℝ) := W a * axisFactor b * A.radial.evalHalf a b
  let up (a b : ℝ) := W a * axisFactor b * A.polar.evalHalf a b
  have dt := ((weight_hasDerivAt k t).mul_const (axisFactor x)).mul hrt
  have dx := ((axis_hasDerivAt x).mul hpx).const_mul (W t)
  have rearrange : (fun u : ℝ => polarFactor u * up t u) =
      fun u => W t * (polarFactor u * axisFactor u * A.polar.evalHalf t u) := by
    funext u
    dsimp only [up]
    ring
  have hv : v = ![ur t x, up t x,
      (Complex.I / (labelAzimuth P.azimuthOrder K.label : ℂ)) *
        (shiftedScale P K.phaseIndex ur t x + 2*ur t x -
          heightDeriv (fun a b => polarFactor b * up a b) t x)] := by
    simp only [v, reducedComps, K, hm, ite_false, low, high]
    rfl
  rw [hv]
  change Tuple.cons (F := Tensor) (a := C0) _ (.cons (a := C0) _
    (.cons (a := C0) _ _)) = .cons (fun _ => ur t x) (.cons (fun _ => up t x)
      (.cons (fun _ => (Complex.I / (labelAzimuth P.azimuthOrder K.label : ℂ)) *
        (shiftedScale P K.phaseIndex ur t x + 2*ur t x -
          heightDeriv (fun a b => polarFactor b * up a b) t x)) _))
  have h0 : rad (vecCoord 0) * (((t^(k.extraLow+2)*(1-t)^(k.extraHigh+1))*(1-x^2)^2 : ℝ) : ℂ) =
      ur t x := by
    simp only [ur,W,weightPoly,axisFactor,hr,Complex.ofReal_mul]
    ring
  have h1 : pol (vecCoord 0) * (((t^(k.extraLow+2)*(1-t)^(k.extraHigh+1))*(1-x^2)^2 : ℝ) : ℂ) =
      up t x := by
    simp only [up,W,weightPoly,axisFactor,hp,Complex.ofReal_mul]
    ring
  rw [h0,h1]
  congr 3
  funext o
  unfold shiftedScale radialScale heightDeriv
  rw [show deriv (fun u => ur u x) t = _ from dt.deriv, rearrange,
    show deriv (fun u => W t * (polarFactor u * axisFactor u * A.polar.evalHalf t u)) x =
      _ from dx.deriv]
  simp only [K,order,labelAzimuth,ur,W,weightPoly,polarFactor,axisFactor,hr,hp,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one,
    Complex.ofReal_ofNat,Complex.ofReal_neg]
  rw [mul_comm (azimuthOrder : ℤ) k.azimuth]
  ring

end
end AlpogeBuckmaster.Translation.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape ProfileKey
open Breakdown.CellCert.GivenFields (heightRatio)
open private parts reduced from Certificate.ProfileKey
noncomputable section

private theorem nonaxis_differentiable (c : Chart) (pre post : List Member)
    (g : MeshLayout) (k : Key) (hm : k.azimuth ≠ 0)
    (hr : 2 ≤ g.radialT.order) (hp : 2 ≤ g.polarX.order)
    (w : (certificate c (pre++Member.nonaxis g k hm hr hp::post)).witness) (t x : ℝ) :
    let rep := Member.nonaxis g k hm hr hp
    let J := (givenJets c (pre++rep::post) w.val).data rep.paperKey
    DifferentiableAt ℝ (fun u : ℝ => J.radial.toSpline.evalHalf u x) t ∧
      DifferentiableAt ℝ (fun u : ℝ => J.polar.toSpline.evalHalf t u) x := by
  intro rep J
  dsimp only [J]
  rw [givenJets_at]
  let s := layout c g
  let W := memberWitness c pre rep post w
  obtain ⟨a,b,ha,hb⟩ := nonaxis_mesh_blocks s k hm hr hp W
  change
    DifferentiableAt ℝ (fun u : ℝ =>
      (JetSpline.decode s.radialT s.radialX (block W.val (radial s) _)).toSpline.evalHalf u x) t ∧
    DifferentiableAt ℝ (fun u : ℝ =>
      (JetSpline.decode s.polarT s.polarX (block W.val (polar s) _)).toSpline.evalHalf t u) x
  have dr := (JetSpline.evalHalf_hasDerivAt _ _ g.radialT_order g.radialX_order a t x).1.differentiableAt
  have dp := (JetSpline.evalHalf_hasDerivAt _ _ g.polarT_order g.polarX_order b t x).2.differentiableAt
  rw [ha] at dr
  rw [hb] at dp
  exact ⟨dr,dp⟩


/-- The certified nonaxisymmetric representative evaluates to the paper's
Cartesian key vector for every parameter, time, and physical query point. -/
theorem nonaxis_evaluate (c : Chart) (pre post : List Member) (g : MeshLayout) (k : Key)
    (hm : k.azimuth ≠ 0) (hr : 2 ≤ g.radialT.order) (hp : 2 ≤ g.polarX.order)
    (w : (certificate c (pre++Member.nonaxis g k hm hr hp::post)).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i : Fin 3) :
    let rep := Member.nonaxis g k hm hr hp
    let rs := pre++rep::post
    let P := movedShapeParams c rs w.val q
    let A := ((givenJets c rs w.val).data rep.paperKey).toAmp
    let s := layout c g
    let env : Tuple Tensor [ProfileKey.Data s,Vec s.parameters,R0,Vec 3] :=
      .cons (memberData c pre rep post w.val) (.cons q
        (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))
    ((ProfileKey.evaluate s k hm hr hp).eval env).get .here (vecCoord i) =
      keyVector P rep.paperKey A σ y i := by
  intro rep rs P A s env
  let v : Tensor (ProfileKey.Data s) := memberData c pre rep post w.val
  let t := chartCoord P y
  let x := heightRatio y
  let z : ℂ := if y 0 = 0 ∧ y 1 = 0 then 0 else keyPhase P rep.paperKey σ y
  let d := (k.phaseIndex : ℝ) * phaseSlope P t
  let rad := ((JetSpline.firstJet s.radialT s.radialX s.radialT_order s.radialX_order).eval
    (.cons (block v (radial s) _) (.cons (fun _ => t) (.cons (fun _ => x) .nil)))).get .here
  let pol := ((JetSpline.firstJet s.polarT s.polarX s.polarT_order s.polarX_order).eval
    (.cons (block v (polar s) _) (.cons (fun _ => t) (.cons (fun _ => x) .nil)))).get .here
  have chart := prepare_nonaxis_member c pre post g k hm hr hp w.val q (fun _ => σ) y
  have phase := nonaxis_moved_phase c pre post g k hm hr hp w q σ y
  have partsSpec := parts_eval s k env v (fun _ => t) (fun _ => x) (ShiftEnclosure.vectorTensor y)
    (fun _ => ‖y‖) (fun _ => ‖y‖^2) q (fun _ => σ) (fun _ => z) (fun _ => d) chart phase
  have jets := nonaxis_firstJets c pre post g k hm hr hp w y
  obtain ⟨dr,dp⟩ := nonaxis_differentiable c pre post g k hm hr hp w t x
  have rv : rad (vecCoord 0) = A.radial.evalHalf t x := jets.1.1
  have rt : rad (vecCoord 1) = deriv (fun a : ℝ => A.radial.evalHalf a x) t := jets.1.2.1
  have pv : pol (vecCoord 0) = A.polar.evalHalf t x := jets.2.1
  have px : pol (vecCoord 2) = deriv (fun b : ℝ => A.polar.evalHalf t b) x := jets.2.2.2
  have radialDiff : HasDerivAt (fun u : ℝ => A.radial.evalHalf u x) (rad (vecCoord 1)) t :=
    rt ▸ dr.hasDerivAt
  have polarDiff : HasDerivAt (fun u : ℝ => A.polar.evalHalf t u) (pol (vecCoord 2)) x :=
    px ▸ dp.hasDerivAt
  have orders : A.lowOrder = k.extraLow+2 ∧ A.highOrder = k.extraHigh+1 := by
    dsimp only [A]
    rw [givenJets_at]
    exact ⟨rfl,rfl⟩
  have components := reduced_nonaxis k hm P rfl A orders.1 orders.2 t x rad pol
    (fun _ => z) (ShiftEnclosure.vectorTensor y) (fun _ => ‖y‖) rv pv radialDiff polarDiff
  let inputs : Tuple Tensor [C3,C3,C0,R0,R0,R0,Vec 3,R0] :=
    .cons rad (.cons pol (.cons (fun _ => z) (.cons (fun _ => d)
      (.cons (fun _ => t) (.cons (fun _ => x)
        (.cons (ShiftEnclosure.vectorTensor y) (.cons (fun _ => ‖y‖) .nil)))))))
  change (parts s k).eval env = inputs at partsSpec
  change (reduced k).eval inputs = _ at components
  unfold ProfileKey.evaluate
  rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, partsSpec, components]
  let comps := reducedComps P rep.paperKey A t x
  refine (cartesian_eval (comps 0) (comps 1) (comps 2) z y i).trans ?_
  by_cases onAxis : y 0 = 0 ∧ y 1 = 0
  · have low : A.lowOrder ≠ 0 := by rw [orders.1]; omega
    rw [keyVector_zero_on_axis P rep.paperKey A σ y hm low onAxis.1 onAxis.2]
    simp [z,onAxis]
  · simp only [z,ite_eq_right onAxis, keyVector,comps,t,x]

end
end AlpogeBuckmaster.Translation.ProfileField
