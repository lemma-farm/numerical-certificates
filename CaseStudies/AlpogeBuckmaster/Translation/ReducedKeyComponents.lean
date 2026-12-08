import Translation.ReducedJetSources

namespace AlpogeBuckmaster.Translation.ReducedJet
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (weightPoly radialScale heightDeriv)
open private t x weight polar shift primary secondary scaled from Certificate.ReducedJet
noncomputable section

private theorem value_nat (v : AtomValues) (n : ℕ) : (OfNat.ofNat (α:=Formula) n).value v = (n : ℂ) := by
  exact Int.cast_natCast n

private theorem value_neg (v : AtomValues) (a : Formula) : (-a).value v = -a.value v := rfl
private theorem value_add (v : AtomValues) (a b : Formula) : (a+b).value v = a.value v+b.value v := rfl
private theorem value_sub (v : AtomValues) (a b : Formula) : (a-b).value v = a.value v-b.value v := rfl
private theorem value_mul (v : AtomValues) (a b : Formula) : (a*b).value v = a.value v*b.value v := rfl
private theorem value_pow (v : AtomValues) (a : Formula) (n : ℕ) : (a^n).value v = (a.value v)^n := rfl

private theorem value_weight (H K : JetSpline) (g : OriginProfile) (A : ℂ)
    (slope : ℕ → ℝ → ℝ) (r z : ℝ) (low high : ℕ) :
    (weight low high).value (decodedInputs H K g A slope r z) = weightPoly low high r := by
  simp [weight,t,weightPoly, value_pow,value_mul,value_sub,value_nat,Formula.value,decodedInputs,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul]

private theorem value_polar (H K : JetSpline) (g : OriginProfile) (A : ℂ)
    (slope : ℕ → ℝ → ℝ) (r z : ℝ) :
    polar.value (decodedInputs H K g A slope r z) = polarFactor z := by
  simp [polar,x,polarFactor,value_sub,value_mul,value_nat,Formula.value,decodedInputs,
    Complex.ofReal_sub, Complex.ofReal_pow,pow_two]

private theorem derivative_of_formula (H K : JetSpline) (g : OriginProfile) (a : ℂ)
    (slope : ℕ → ℝ → ℝ) (r z : ℝ) (smooth : SmoothChart H K g r z) (f : Formula)
    (noSlope : ∀ n, (Source.slope,n,0) ∉ f.atoms) :
    let v := decodedInputs H K g a slope r z
    deriv (fun p => f.value (decodedInputs H K g a slope p z)) r = (f.partial .radial).value v ∧
    deriv (fun p => f.value (decodedInputs H K g a slope r p)) z = (f.partial .height).value v := by
  intro v
  have ht := decoded_hasDerivAt H K g a slope (hasDerivAt_id r) (hasDerivAt_const r z)
    smooth f (fun n h => (noSlope n h).elim)
  have hx := decoded_hasDerivAt H K g a slope (hasDerivAt_const z r) (hasDerivAt_id z)
    smooth f (fun n h => (noSlope n h).elim)
  exact ⟨by simpa [v,id] using ht.deriv, by simpa [v,id] using hx.deriv⟩

/-- The zeroth entries of the nonaxis chart jet are the paper's reduced
components, using the ordinary decoded splines in both amplitude slots. -/
theorem nonaxis_eq_reducedComps (P : ShapeParams) (κ : FieldKey) (A : KeyAmp)
    (H K : JetSpline) (nonzero : κ.label.1 ≠ 0)
    (hH : H.toSpline = A.radial) (hK : K.toSpline = A.polar)
    (slope : ℕ → ℝ → ℝ) (r z : ℝ)
    (hs : slope 0 r = (κ.phaseIndex : ℝ)*phaseSlope P r)
    (smooth : SmoothChart H K P.origin r z) (i : Fin 3) :
    (nonaxis (labelAzimuth P.azimuthOrder κ.label) A.lowOrder A.highOrder i).value
      (decodedInputs H K P.origin A.axisCoef slope r z) = reducedComps P κ A r z i := by
  let data := decodedInputs H K P.origin A.axisCoef slope
  let W := weight A.lowOrder A.highOrder
  let R := W * polar^2 * primary
  let V := W * polar^2 * secondary
  let ur (u v : ℝ) := weightPoly A.lowOrder A.highOrder u * axisFactor v * A.radial.evalHalf u v
  let up (u v : ℝ) := weightPoly A.lowOrder A.highOrder u * axisFactor v * A.polar.evalHalf u v
  have R_eq (u v : ℝ) : R.value (data u v) = ur u v := by
    simp only [R,ur,data,W,value_mul,value_pow,value_weight,value_polar,primary,Formula.value,
      decodedInputs,JetSpline.mixedTrace_zero,hH,polarFactor,axisFactor,Complex.ofReal_pow]
  have V_eq (u v : ℝ) : V.value (data u v) = up u v := by
    simp only [V,up,data,W,value_mul,value_pow,value_weight,value_polar,secondary,Formula.value,
      decodedInputs,JetSpline.mixedTrace_zero,hK,polarFactor,axisFactor,Complex.ofReal_pow]
  have polar_eq (u v : ℝ) : (polar*V).value (data u v) = polarFactor v * up u v := by
    simp only [value_mul, V_eq, data, value_polar]
  have Rt : (R.partial .radial).value (data r z) = deriv (fun u => ur u z) r := by
    rw [← (derivative_of_formula H K P.origin A.axisCoef slope r z smooth R (by
      intro n
      simp [R,W,weight,polar,primary,t,x,Formula.atoms,HMul.hMul,Mul.mul,HPow.hPow,Pow.pow,NPow.npow,HSub.hSub,Sub.sub,
        HAdd.hAdd,Add.add,Neg.neg,OfNat.ofNat])).1]
    simp only [data, R_eq]
  have Vx : ((polar*V).partial .height).value (data r z) =
      deriv (fun v => polarFactor v * up r v) z := by
    rw [← (derivative_of_formula H K P.origin A.axisCoef slope r z smooth (polar*V) (by
      intro n
      simp [V,W,weight,polar,secondary,t,x,Formula.atoms,HMul.hMul,Mul.mul,HPow.hPow,Pow.pow,NPow.npow,HSub.hSub,Sub.sub,
        HAdd.hAdd,Add.add,Neg.neg,OfNat.ofNat])).2]
    simp only [data, polar_eq]
  simp only [reducedComps, ite_eq_right nonzero]
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  · exact R_eq r z
  · exact V_eq r z
  · change ((Formula.imaginary _) * (scaled R - (polar*V).partial .height)).value (data r z) = _
    simp only [scaled,shift,t,value_add,value_mul,value_sub,value_nat, Formula.value,R_eq,Rt,Vx,
      shiftedScale,radialScale,heightDeriv]
    change _ = (Complex.I / _) * (_ + 2 * ur r z - _)
    simp only [data, decodedInputs, hs, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, div_one]
    ring

/-- The axisymmetric components use the actual origin correction, stream,
and swirl, with the chart partials in the stream formulas. -/
theorem axis_eq_reducedComps (P : ShapeParams) (κ : FieldKey) (A : KeyAmp)
    (H K : JetSpline) (zero : κ.label.1 = 0)
    (hH : H.toSpline = A.stream) (hK : K.toSpline = A.swirl)
    (slope : ℕ → ℝ → ℝ) (r z : ℝ)
    (hs : slope 0 r = (κ.phaseIndex : ℝ)*phaseSlope P r)
    (smooth : SmoothChart H K P.origin r z) (i : Fin 3) :
    (axis A.highOrder i).value (decodedInputs H K P.origin A.axisCoef slope r z) = reducedComps P κ A r z i := by
  let data := decodedInputs H K P.origin A.axisCoef slope
  let W := weight 1 A.highOrder
  let F := (Formula.source .axisCoefficient 0 0 * Formula.source .origin 0 0 * x + primary)
  have F_eq (u v : ℝ) : F.value (data u v) = streamValue P A u v := by
    simp [F,data,streamValue,x,primary,value_add,value_mul,Formula.value,decodedInputs,originTrace_zero,
      JetSpline.mixedTrace_zero,hH,Complex.ofReal_mul,mul_assoc]
  have polar_eq (u v : ℝ) : (polar*F).value (data u v) = polarFactor v * streamValue P A u v := by
    simp only [value_mul, F_eq, data, value_polar]
  have weighted_eq (u v : ℝ) : (W*F).value (data u v) =
      weightPoly 1 A.highOrder u * streamValue P A u v := by
    simp only [value_mul, F_eq, W, data, value_weight]
  have sx : ((polar*F).partial .height).value (data r z) =
      deriv (fun v => polarFactor v * streamValue P A r v) z := by
    rw [← (derivative_of_formula H K P.origin A.axisCoef slope r z smooth (polar*F) (by
      intro n
      simp [F,polar,primary,x,Formula.atoms,HMul.hMul,Mul.mul,HSub.hSub,Sub.sub,HAdd.hAdd,Add.add,
        Neg.neg,OfNat.ofNat])).2]
    simp only [data, polar_eq]
  have st : ((W*F).partial .radial).value (data r z) =
      deriv (fun u => weightPoly 1 A.highOrder u * streamValue P A u z) r := by
    rw [← (derivative_of_formula H K P.origin A.axisCoef slope r z smooth (W*F) (by
      intro n
      simp [W,F,weight,t,primary,x,Formula.atoms,HMul.hMul,Mul.mul,HPow.hPow,Pow.pow,NPow.npow,HSub.hSub,Sub.sub,
        HAdd.hAdd,Add.add,Neg.neg,OfNat.ofNat])).1]
    simp only [data, weighted_eq]
  simp only [reducedComps, ite_eq_left zero]
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  · change (-(W*(polar*F).partial .height)).value (data r z) = _
    simp only [value_neg,value_mul,sx,W,data,value_weight,heightDeriv]
    rfl
  · change (-(scaled (W*F))).value (data r z) = -(shiftedScale P κ.phaseIndex
      (fun t' x' => weightPoly 1 A.highOrder t' * streamValue P A t' x') r z +
        2 * (weightPoly 1 A.highOrder r * streamValue P A r z))
    have w0 : W.value (data r z) = weightPoly 1 A.highOrder r := value_weight H K P.origin A.axisCoef slope r z 1 A.highOrder
    simp only [scaled,shift,t,value_neg,value_add,value_mul,value_sub,value_nat, Formula.value,
      st,shiftedScale,radialScale, w0, F_eq]
    simp only [data, decodedInputs, hs, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, div_one]
    ring
  · change (W*secondary).value (data r z) = _
    simp only [value_mul,W,data,value_weight,secondary,Formula.value,decodedInputs,JetSpline.mixedTrace_zero,hK]
    rfl

end
end AlpogeBuckmaster.Translation.ReducedJet
