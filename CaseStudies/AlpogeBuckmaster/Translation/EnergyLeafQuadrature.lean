import Translation.EnergyLeafComponent
import Translation.EnergyLeafMoments

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open MeasureTheory Polynomial
open Breakdown.CellCert Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellEnergy
noncomputable section

/-- The resolved energy form reads only these finite families of basis polynomials. -/
structure BasisPolynomials (Q q : ℕ) where
  radial : Fin (Q + 1) → Polynomial ℝ
  height : Fin (Q + 1) → Polynomial ℝ
  radialFace : Fin (q + 1) → Polynomial ℝ
  heightFace : Fin (q + 1) → Polynomial ℝ

def BasisPolynomials.ofBases (B : CellBases) (Q q : ℕ) : BasisPolynomials Q q where
  radial j := radialPoly B j
  height l := heightPoly B l
  radialFace j := radialPoly B j
  heightFace l := heightPoly B l

private abbrev Separable := Polynomial ℝ × Polynomial ℝ

namespace Separable

def eval (P : Separable) (p : ℝ × ℝ) : ℝ := P.1.eval p.1 * P.2.eval p.2

def prod (P Q : Separable) : Separable := (P.1 * Q.1, P.2 * Q.2)

def neg (P : Separable) : Separable := (-P.1, P.2)

def dr (P : Separable) : Separable := (P.1.derivative, P.2)

def dz (P : Separable) : Separable := (P.1, P.2.derivative)

def mon (j l : ℕ) : Separable := (X ^ j, X ^ l)

def integral (K : CellBox) (P : Separable) : ℝ := rectMoment K P.1 P.2

@[simp] theorem eval_prod (P Q : Separable) (p : ℝ × ℝ) :
    (P.prod Q).eval p = P.eval p * Q.eval p := by
  simp only [prod, eval, eval_mul]
  ring

@[simp] theorem eval_neg (P : Separable) (p : ℝ × ℝ) : P.neg.eval p = -P.eval p := by
  simp [neg, eval]

theorem eval_dr (P : Separable) (p : ℝ × ℝ) : P.dr.eval p = radialSlope P.eval p :=
  (radialSlope_eval_mul P.1 P.2 p).symm

theorem eval_dz (P : Separable) (p : ℝ × ℝ) : P.dz.eval p = heightSlope P.eval p :=
  (heightSlope_eval_mul P.1 P.2 p).symm

@[simp] theorem eval_mon (j l : ℕ) (p : ℝ × ℝ) : (mon j l).eval p = CellEnergy.monomial j l p := by
  simp [mon, eval, CellEnergy.monomial]

theorem integral_eq {K : CellBox} (hK : IsCellBox K) (P : Separable) :
    P.integral K = rectIntegral K P.eval :=
  (rectIntegral_eval_mul hK P.1 P.2).symm

theorem integral_congr {K : CellBox} (hK : IsCellBox K) (P : Separable) (f : ℝ × ℝ → ℝ)
    (h : ∀ᵐ p ∂volume, P.eval p = f p) : P.integral K = rectIntegral K f := by
  rw [integral_eq hK, rectIntegral, rectIntegral]
  exact integral_congr_ae (ae_restrict_of_ae h)

end Separable

private def volumeBasis (P : BasisPolynomials Q q) (jl : Fin (Q+1) × Fin (Q+1)) : Separable :=
  (P.radial jl.1, P.height jl.2)

@[simp] private theorem volumeBasis_eval (B : CellBases) (jl : Fin (Q+1) × Fin (Q+1))
    (p : ℝ × ℝ) : (volumeBasis (BasisPolynomials.ofBases B Q q) jl).eval p =
      basisFn B jl.1 jl.2 p := by
  simp [volumeBasis, BasisPolynomials.ofBases, Separable.eval, basisFn]

@[simp] private theorem volumeBasis_function (B : CellBases) (jl : Fin (Q+1) × Fin (Q+1)) :
    (volumeBasis (BasisPolynomials.ofBases B Q q) jl).eval = basisFn B jl.1 jl.2 :=
  funext (volumeBasis_eval B jl)

private def testMoments (K : CellBox) (P : BasisPolynomials Q q) {A : Type}
    (pair : A → Separable) (gram : A → A → Separable) : ComponentTestMoments Q A where
  pair a jl := ((volumeBasis P jl).prod (pair a)).integral K
  gram a b := (gram a b).integral K

private theorem testMoments_eq {K : CellBox} (hK : IsCellBox K) (B : CellBases)
    (Q q : ℕ) {A : Type} (pair : A → Separable) (gram : A → A → Separable)
    (f : A → ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ) (g : A → ℝ × ℝ → ℝ)
    (hp : ∀ a, ∀ᵐ p ∂volume, (pair a).eval p = f a p)
    (hg : ∀ a b, ∀ᵐ p ∂volume, (gram a b).eval p = w p * g a p * g b p) :
    testMoments K (BasisPolynomials.ofBases B Q q) pair gram = paperComponentTestMoments K B Q f w g := by
  unfold testMoments paperComponentTestMoments
  congr 1
  · funext a jl
    apply Separable.integral_congr hK
    filter_upwards [hp a] with p ha
    simp [ha]
  · funext a b
    exact Separable.integral_congr hK (gram a b) _ (hg a b)

private def rWeight : Separable := (X, 1)

private def radialProjectWeight (K : CellBox) : Separable :=
  (lineWeightPoly K * (1 - refRPoly K ^ 2), 1)

private def heightProjectWeight (K : CellBox) : Separable :=
  (lineWeightPoly K, 1 - refZPoly K ^ 2)

@[simp] private theorem radialProjectWeight_eval (K : CellBox) (p : ℝ × ℝ) :
    (radialProjectWeight K).eval p = K.lineWeight p.1 * (1 - K.refR p.1 ^ 2) := by
  simp [radialProjectWeight, Separable.eval]

@[simp] private theorem heightProjectWeight_eval (K : CellBox) (p : ℝ × ℝ) :
    (heightProjectWeight K).eval p = K.lineWeight p.1 * (1 - K.refZ p.2 ^ 2) := by
  simp [heightProjectWeight, Separable.eval]

private def radialInnerPoly (K : CellBox) : Separable :=
  ((X - C K.r₁) * (1 - refRPoly K ^ 2), 1)

private def heightInnerPoly (K : CellBox) : Separable :=
  (X - C K.r₁, 1 - refZPoly K ^ 2)

private def radialOuterPoly (K : CellBox) (j l : ℕ) : Separable :=
  Separable.prod (lineWeightPoly K, 1) (Separable.mon j l)

private def radialOuterWeight (K : CellBox) : Separable :=
  (X * refRPoly K, 1)

private def heightOuterWeight (K : CellBox) : Separable :=
  (X, refZPoly K)

private def offWeightPoly (K : CellBox) : Separable :=
  ((C K.r₂ - X) * C K.r₂⁻¹, 1)

@[simp] private theorem offWeightPoly_eval (K : CellBox) (p : ℝ × ℝ) :
    (offWeightPoly K).eval p = (K.r₂ - p.1) * K.r₂⁻¹ := by
  simp [offWeightPoly, Separable.eval]

private def weightedGram {A : Type} (W : Separable) (test : A → Separable) (a b : A) : Separable :=
  (W.prod (test a)).prod (test b)

private theorem radialInnerPoly_eval (K : CellBox) (p : ℝ × ℝ) :
    (radialInnerPoly K).eval p = radialInnerWeight K p := by
  simp [radialInnerPoly, Separable.eval, radialInnerWeight]

private theorem heightInnerPoly_eval (K : CellBox) (p : ℝ × ℝ) :
    (heightInnerPoly K).eval p = heightInnerWeight K p := by
  simp [heightInnerPoly, Separable.eval, heightInnerWeight]

private theorem radialOuterPoly_eval (K : CellBox) (j l : ℕ) (p : ℝ × ℝ) :
    (radialOuterPoly K j l).eval p = radialOuterTest K j l p := by
  rw [radialOuterPoly, Separable.eval_prod, Separable.eval_mon]
  simp [Separable.eval, radialOuterTest]

private theorem radialOuterWeight_eval (K : CellBox) (p : ℝ × ℝ) :
    (radialOuterWeight K).eval p = p.1 * K.refR p.1 := by
  simp [radialOuterWeight, Separable.eval]

private theorem heightOuterWeight_eval (K : CellBox) (p : ℝ × ℝ) :
    (heightOuterWeight K).eval p = p.1 * K.refZ p.2 := by
  simp [heightOuterWeight, Separable.eval]

@[simp] private theorem rWeight_eval (p : ℝ × ℝ) : rWeight.eval p = p.1 := by
  simp [rWeight, Separable.eval]

private theorem angularPoly_eval (j l : ℕ) (p : ℝ × ℝ) :
    (rWeight.prod (Separable.mon j l)).eval p = angularTest j l p := by
  simp [angularTest]

open Classical in
/-- All projection, test, boundary, and angular moments evaluated by polynomial arithmetic. -/
def finiteComponentMoments (K : CellBox) (P : BasisPolynomials Q q) : ComponentMoments Q q where
  radialProj a b := K.innerRadius *
    (((radialProjectWeight K).prod (volumeBasis P a).dr).prod (volumeBasis P b).dr).integral K
  heightProj a b := K.innerRadius *
    (((heightProjectWeight K).prod (volumeBasis P a).dz).prod (volumeBasis P b).dz).integral K
  radialInner :=
    let test (jl : Fin (Q-1) × Fin (Q+1)) := Separable.mon jl.1 jl.2
    testMoments K P (fun jl => ((radialInnerPoly K).prod (test jl)).dr.neg)
      (weightedGram (radialInnerPoly K) test)
  heightInner :=
    let test (jl : Fin Q × Fin Q) := Separable.mon jl.1 jl.2
    testMoments K P (fun jl => ((heightInnerPoly K).prod (test jl)).dz.neg)
      (weightedGram (heightInnerPoly K) test)
  radialOuter :=
    let test (jl : Fin Q × Fin (q+1)) := radialOuterPoly K jl.1 jl.2
    testMoments K P (fun jl => ((radialOuterWeight K).prod (test jl)).dr.neg)
      (weightedGram rWeight test)
  heightOuter :=
    let test (jl : Fin (q+1) × Fin (Q+1)) := Separable.mon jl.1 jl.2
    testMoments K P (fun jl => ((heightOuterWeight K).prod (test jl)).dz.neg)
      (weightedGram rWeight test)
  angularAxis :=
    let test (jl : Fin (Q+1) × Fin (Q+1)) := rWeight.prod (Separable.mon jl.1 jl.2)
    testMoments K P test (weightedGram rWeight test)
  angularOff :=
    let test (jl : Fin Q × Fin (Q+1)) := Separable.mon jl.1 jl.2
    testMoments K P (fun jl => (offWeightPoly K).prod (test jl))
      (weightedGram (rWeight.prod (offWeightPoly K)) test)
  heightMoment l l' := polyMoment K.z₁ K.z₂ (X ^ l.val * P.heightFace l')
  radialMoment j j' := polyMoment K.r₁ K.r₂ (lineWeightPoly K * X ^ j.val * P.radialFace j')
  radialEndpoint e j :=
    let r := if e = 0 then K.r₁ else K.r₂
    r * K.lineWeight r * r ^ j.val
  heightEndpoint e l := (if e = 0 then K.z₁ else K.z₂) ^ l.val
  radiusInverse := K.r₂⁻¹
  onAxis := decide (K.r₁ = 0)

private theorem radius_ne_zero_ae : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
  · exact (Measure.ae_ne volume (0 : ℝ)).mono (fun r hr => ae_of_all _ (fun _ => hr))
  · exact (measurable_fst (measurableSet_singleton (0 : ℝ))).compl

/-- The finite arithmetic gives all the moments used by the paper's component form. -/
theorem finiteComponentMoments_eq {K : CellBox} (hK : IsCellBox K) (B : CellBases) (Q q : ℕ) :
    finiteComponentMoments K (BasisPolynomials.ofBases B Q q) = paperComponentMoments K B Q q := by
  classical
  have hr₂ : K.r₂ ≠ 0 := (hK.r_order.1.trans_lt hK.r_order.2).ne'
  unfold finiteComponentMoments paperComponentMoments
  congr 1
  · funext a b
    congr 1
    apply Separable.integral_congr hK
    apply ae_of_all
    intro p
    simp [Separable.eval_dr]
  · funext a b
    congr 1
    apply Separable.integral_congr hK
    apply ae_of_all
    intro p
    simp [Separable.eval_dz]
  · apply testMoments_eq hK
    · intro jl
      apply ae_of_all
      intro p
      rw [Separable.eval_neg, Separable.eval_dr]
      exact congrArg (fun f => -radialSlope f p) (funext (fun x => by simp [radialInnerPoly_eval]))
    · intro a b
      apply ae_of_all
      intro p
      simp [weightedGram, radialInnerPoly_eval]
  · apply testMoments_eq hK
    · intro jl
      apply ae_of_all
      intro p
      rw [Separable.eval_neg, Separable.eval_dz]
      exact congrArg (fun f => -heightSlope f p) (funext (fun x => by simp [heightInnerPoly_eval]))
    · intro a b
      apply ae_of_all
      intro p
      simp [weightedGram, heightInnerPoly_eval]
  · apply testMoments_eq hK
    · intro jl
      apply ae_of_all
      intro p
      rw [Separable.eval_neg, Separable.eval_dr]
      exact congrArg (fun f => -radialSlope f p) (funext (fun x => by simp [radialOuterPoly_eval, radialOuterWeight_eval]))
    · intro a b
      apply ae_of_all
      intro p
      simp [weightedGram, radialOuterPoly_eval]
  · apply testMoments_eq hK
    · intro jl
      apply ae_of_all
      intro p
      rw [Separable.eval_neg, Separable.eval_dz]
      exact congrArg (fun f => -heightSlope f p) (funext (fun x => by simp [heightOuterWeight_eval]))
    · intro a b
      apply ae_of_all
      intro p
      simp [weightedGram]
  · apply testMoments_eq hK
    · intro a
      exact ae_of_all _ (angularPoly_eval a.1 a.2)
    · intro a b
      apply ae_of_all
      intro p
      simp [weightedGram, angularTest]
  · apply testMoments_eq hK
    · intro a
      filter_upwards [radius_ne_zero_ae] with p hp
      simp [angularOffWeight, angularTest]
      field_simp [hp, hr₂]
    · intro a b
      filter_upwards [radius_ne_zero_ae] with p hp
      simp [weightedGram, angularOffWeight, angularTest]
      field_simp [hp, hr₂]
  · funext l l'
    rw [← integral_Icc_eval hK.z_order.2.le]
    simp [BasisPolynomials.ofBases, heightMoment]
  · funext j j'
    rw [← integral_Icc_eval hK.r_order.2.le]
    simp [BasisPolynomials.ofBases, radialMoment]

end
end AlpogeBuckmaster.Translation.EnergyLeaf
