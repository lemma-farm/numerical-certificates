import Translation.EnergyLeafMomentPolynomial

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates Polynomial
open Breakdown.CellCert.CellAnalysis
open private Separable volumeBasis testMoments rWeight radialProjectWeight heightProjectWeight
  radialInnerPoly heightInnerPoly radialOuterPoly radialOuterWeight heightOuterWeight offWeightPoly weightedGram
  from Translation.EnergyLeafQuadrature
open private reference oneSubSq offPolynomial volume testMaps weighted SeparableMap
  from Certificate.EnergyLeafMomentMaps
noncomputable section

theorem BasisPolynomialMaps.ofTables_decode (radial height : TensorMap [P] [RealNode.Mat count count])
    (Q q : ℕ) (hQ : Q < count) (hq : q < count) (w : Tensor P) :
    (ofTables radial height Q q hQ hq).decode w =
      BasisPolynomials.ofBases
        (BasisTables.decode ⟨(radial.eval (.cons w .nil)).get .here,(height.eval (.cons w .nil)).get .here⟩) Q q := by
  unfold BasisPolynomialMaps.decode BasisPolynomialMaps.ofTables BasisPolynomials.ofBases
  congr 1 <;> funext j <;> simp [MomentPolynomial.decode_basis, radialPoly, heightPoly, BasisTables.decode]

private def decodeSeparable (a : SeparableMap P) (w : Tensor P) : Separable :=
  (a.1.decode w,a.2.decode w)

@[simp] private theorem decode_pair (a b : MomentPolynomial P) (w : Tensor P) :
    decodeSeparable (a,b) w = (a.decode w,b.decode w) := rfl

@[simp] private theorem sepMul (a b : SeparableMap P) (w : Tensor P) :
    decodeSeparable (a.mul b) w = (decodeSeparable a w).prod (decodeSeparable b w) := by
  simp [SeparableMap.mul, decodeSeparable, Separable.prod]

@[simp] private theorem sepNeg (a : SeparableMap P) (w : Tensor P) :
    decodeSeparable a.neg w = (decodeSeparable a w).neg := by
  simp [SeparableMap.neg, decodeSeparable, Separable.neg]

@[simp] private theorem sepDr (a : SeparableMap P) (w : Tensor P) :
    decodeSeparable a.dr w = (decodeSeparable a w).dr := by
  simp [SeparableMap.dr, decodeSeparable, Separable.dr]

@[simp] private theorem sepDz (a : SeparableMap P) (w : Tensor P) :
    decodeSeparable a.dz w = (decodeSeparable a w).dz := by
  simp [SeparableMap.dz, decodeSeparable, Separable.dz]

@[simp] private theorem sepMonic (j l : ℕ) (w : Tensor P) :
    decodeSeparable (SeparableMap.monic (P := P) j l) w = Separable.mon j l := by
  simp [SeparableMap.monic, decodeSeparable, Separable.mon]

@[simp] private theorem sepMoment (K : MomentWalls P) (a : SeparableMap P) (w : Tensor P) :
    readReal (SeparableMap.moment K a) w = (decodeSeparable a w).integral (K.decode w) := by
  simp [decodeSeparable, SeparableMap.moment, Separable.integral, MomentWalls.decode, rectMoment]

@[simp] private theorem sepVolume (B : BasisPolynomialMaps P Q q) (j : Fin (Q+1) × Fin (Q+1))
    (w : Tensor P) : decodeSeparable (volume B j) w = volumeBasis (B.decode w) j := rfl

@[simp] private theorem sepWeighted {A : Type} (W : SeparableMap P) (test : A → SeparableMap P)
    (a b : A) (w : Tensor P) :
    decodeSeparable (weighted W test a b) w =
      weightedGram (decodeSeparable W w) (fun i => decodeSeparable (test i) w) a b := by
  simp [weighted, weightedGram]

@[simp] private theorem testMaps_eval {A : Type} (K : MomentWalls P) (B : BasisPolynomialMaps P Q q)
    (f : A → SeparableMap P) (g : A → A → SeparableMap P) (w : Tensor P) :
    (testMaps K B f g).decode w =
      testMoments (K.decode w) (B.decode w) (fun i => decodeSeparable (f i) w)
        (fun i j => decodeSeparable (g i j) w) := by
  unfold testMaps ComponentTestMomentMaps.decode testMoments
  congr 1 <;> funext a b <;> simp

@[simp] private theorem lineWeight_eval (K : MomentWalls P) (w : Tensor P) :
    K.lineWeight.decode w = lineWeightPoly (K.decode w) := by
  simp only [MomentWalls.lineWeight,MomentWalls.axis, MomentPolynomial.decode_cons,
    MomentPolynomial.decode_nil,realSub_eval,realLiteral_eval,Int.cast_one,realZeroFlag_eval,
    lineWeightPoly, MomentWalls.decode,add_zero]
  by_cases h : readReal K.rLo w = 0 <;> simp [h, ← X_pow_eq_monomial]

@[simp] private theorem innerRadius_eval (K : MomentWalls P) (w : Tensor P) :
    readReal K.innerRadius w = (K.decode w).innerRadius := by
  simp only [MomentWalls.innerRadius, MomentWalls.axis, realAdd_eval, realMul_eval, realSub_eval,
    realLiteral_eval, Int.cast_one, realZeroFlag_eval, CellBox.innerRadius, MomentWalls.decode]
  split <;> simp_all

@[simp] private theorem reference_eval (lo hi : RealMap P) (w : Tensor P) :
    (reference lo hi).decode w =
      (C 2 * X - C (readReal lo w) - C (readReal hi w)) * C (readReal hi w-readReal lo w)⁻¹ := by
  apply Polynomial.funext
  intro x
  simp [reference, div_eq_mul_inv, sub_eq_add_neg]
  ring

@[simp] private theorem oneSubSq_eval (a : MomentPolynomial P) (w : Tensor P) :
    (oneSubSq a).decode w = 1 - a.decode w ^ 2 := by
  simp [oneSubSq, pow_two, sub_eq_add_neg]

@[simp] private theorem offPolynomial_eval (K : MomentWalls P) (w : Tensor P) :
    (offPolynomial K).decode w = (offWeightPoly (K.decode w)).1 := by
  apply Polynomial.funext
  intro x
  simp [offPolynomial,offWeightPoly,div_eq_mul_inv,sub_eq_add_neg,MomentWalls.decode]
  ring

private theorem endpoint_eval (K : MomentWalls P) (e : Fin 2) (j : ℕ) (w : Tensor P) :
    let r := if e = 0 then K.rLo else K.rHi
    readReal (realMul (realMul r (K.lineWeight.value r)) (realPow r j)) w =
      let x := if e = 0 then (K.decode w).r₁ else (K.decode w).r₂
      x * (K.decode w).lineWeight x * x ^ j := by
  simp only [realMul_eval,MomentPolynomial.value_eval, lineWeight_eval,lineWeightPoly_eval, realPow_eval]
  split <;> rfl

set_option maxHeartbeats 750000 in
/-- Exact quadrature on every component tensor. The paper integral theorem
separately uses the certified ordering of the physical walls. -/
theorem finiteComponentMomentMaps_eval (K : MomentWalls P) (B : BasisPolynomialMaps P Q q)
    (w : Tensor P) :
    (finiteComponentMomentMaps K B).decode w = finiteComponentMoments (K.decode w) (B.decode w) := by
  unfold finiteComponentMomentMaps ComponentMomentMaps.decode finiteComponentMoments
  congr 1
  · funext a b
    simp [radialProjectWeight, refRPoly, MomentWalls.decode]
  · funext a b
    simp [heightProjectWeight, refZPoly, MomentWalls.decode]
  · simp only [testMaps_eval]
    congr 1 <;> funext a <;> (try funext b) <;>
      simp [radialInnerPoly, refRPoly, MomentWalls.decode, sub_eq_add_neg]
  · simp only [testMaps_eval]
    congr 1 <;> funext a <;> (try funext b) <;>
      simp [heightInnerPoly, refZPoly, MomentWalls.decode, sub_eq_add_neg]
  · simp only [testMaps_eval]
    congr 1 <;> funext a <;> (try funext b) <;>
      simp [radialOuterPoly, radialOuterWeight, rWeight, refRPoly, MomentWalls.decode]
  · simp only [testMaps_eval]
    congr 1 <;> funext a <;> (try funext b) <;>
      simp [heightOuterWeight, rWeight, refZPoly, MomentWalls.decode]
  · simp only [testMaps_eval]
    congr 1 <;> funext a <;> (try funext b) <;> simp [rWeight]
  · simp only [testMaps_eval]
    congr 1 <;> funext a <;> (try funext b) <;> simp [rWeight, offWeightPoly]
  · funext a b; simp [MomentWalls.decode,BasisPolynomialMaps.decode]
  · funext a b; simp [MomentWalls.decode,BasisPolynomialMaps.decode]
  · funext e j; exact endpoint_eval K e j.val w
  · funext e j
    change readReal (realPow (if e = 0 then K.zLo else K.zHi) j.val) w = _
    by_cases h : e = 0 <;> simp [h, MomentWalls.decode]
  · simp [MomentWalls.decode, one_div]
  · simp only [MomentWalls.axis, realZeroFlag_eval, MomentWalls.decode]
    split <;> simp_all

theorem finiteComponentMomentMaps_axis (K : MomentWalls P) (B : BasisPolynomialMaps P Q q)
    (w : Tensor P) :
    readReal (finiteComponentMomentMaps K B).onAxis w =
      if ((finiteComponentMomentMaps K B).decode w).onAxis then 1 else 0 := by
  rw [finiteComponentMomentMaps_eval]
  simp only [finiteComponentMomentMaps, MomentWalls.axis, realZeroFlag_eval, finiteComponentMoments, MomentWalls.decode]
  split <;> simp_all

end
end AlpogeBuckmaster.Translation.EnergyLeaf
