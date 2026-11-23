import Translation.AssemblyRowOwnMoments
import Translation.AssemblyRowCrossBounded

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula Breakdown.CertCell.CellCalculus
open EnergyLeaf MeasureTheory Polynomial
noncomputable section

/-- The angular derivative's radius cancels before computing the moment. -/
def ownTestPair (K : CellBox) (B : CellBases) (j l : ℕ) (P : CellPoly)
    (radial height : Polynomial ℝ) : ℂ :=
  separatedMoment K.r₁ K.r₂ K.z₁ K.z₂ (fun i q => starRingEnd ℂ (P.coef i q))
    (fun i => radialPoly B j * radial * referenceRadial K i)
    (fun q => heightPoly B l * height * referenceHeight K q)

theorem ownTestPair_eq (K : CellBox) (B : CellBases) (j l : ℕ) (P : CellPoly)
    (radial height : Polynomial ℝ) :
    ownTestPair K B j l P radial height =
      ∫ p in K.rect, ((radial.eval p.1 : ℝ) : ℂ) * ((height.eval p.2 : ℝ) : ℂ) *
        basisValue B j l p * starRingEnd ℂ (P.eval K p) := by
  unfold ownTestPair
  rw [separatedMoment_eq]
  apply integral_congr_ae
  filter_upwards with p
  simp only [CellPoly.eval, basisValue, eval_mul, radialPoly_eval, heightPoly_eval, referenceRadial_eval,
    referenceHeight_eval, map_sum, map_mul, map_pow, Complex.conj_ofReal, Finset.mul_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  ring

def finiteOwnVelocityRow (L : CellLayout) (freq : ℝ) (P : CellPoly) (j l : ℕ) : ℂ :=
  ((freq : ℂ) * Complex.I + 1 / 2) * ownTestPair L.box L.bases j l P X 1

theorem finiteOwnVelocityRow_eq (L : CellLayout) (freq : ℝ) (φ : Fin 3 → CellPoly)
    (a : Fin 3) (j l : ℕ) :
    finiteOwnVelocityRow L freq (φ a) j l = ownVelocityRow L freq φ a j l := by
  simp [finiteOwnVelocityRow, ownVelocityRow, ownTestPair_eq]

private def turnEntry (k : ℝ) (a b : Fin 3) : ℂ :=
  (if a = b then (k : ℂ) * Complex.I else 0) +
    (if a = 0 ∧ b = 1 then -1 else if a = 1 ∧ b = 0 then 1 else 0)

private theorem turnVector_sum (k : ℝ) (a : Fin 3) (x : Fin 3 → ℂ) :
    turnVector k x a = ∑ b, turnEntry k a b * x b := by
  fin_cases a <;> simp [turnEntry, turnVector, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, sub_eq_add_neg, add_comm]

def finiteAngularRow (L : CellLayout) (k : ℝ) (φ : Fin 3 → CellPoly) (a : Fin 3)
    (j l : ℕ) : ℂ :=
  ∑ b : Fin 3, starRingEnd ℂ (turnEntry k a b) * ownTestPair L.box L.bases j l (φ b) 1 1

private theorem ownAngular_eq (L : CellLayout) (k : ℝ) (φ : Fin 3 → CellPoly) (a : Fin 3)
    (j l : ℕ) (b : Fin 3) (h₀ : b ≠ 0) (h₂ : b ≠ 2) :
    finiteAngularRow L k φ a j l = ownStrainRow L k φ a b j l := by
  let K := L.box
  have cancel : (fun p : ℝ × ℝ => (p.1 : ℂ) * basisValue L.bases j l p *
      (starRingEnd ℂ (testGrad K k φ p a b) + (1 / 2 : ℂ) * frameWeight p b *
        starRingEnd ℂ ((φ a).eval K p))) =ᵐ[volume.restrict K.rect]
      (fun p => basisValue L.bases j l p * starRingEnd ℂ (turnVector k (testValue K φ p) a)) := by
    filter_upwards [ae_radial_ne_zero K] with p hp
    have hpc : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
    simp only [testGrad, frameWeight, h₀, h₂, ite_false, mul_zero, zero_mul, add_zero, map_div₀,
      Complex.conj_ofReal]
    field_simp [hpc]
  unfold ownStrainRow
  rw [integral_congr_ae cancel]
  simp_rw [turnVector_sum, map_sum, map_mul, Finset.mul_sum]
  let f (c : Fin 3) (p : ℝ × ℝ) :=
    starRingEnd ℂ (turnEntry k a c) *
      (basisValue L.bases j l p * starRingEnd ℂ ((φ c).eval K p))
  have point (p : ℝ × ℝ) : (∑ c : Fin 3, f c p) =
      ∑ c, basisValue L.bases j l p *
        (starRingEnd ℂ (turnEntry k a c) * starRingEnd ℂ (testValue K φ p c)) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [f, testValue]
    ring
  simp_rw [← point]
  rw [integral_finsetSum]
  · unfold finiteAngularRow
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ownTestPair_eq, integral_const_mul]
    simp only [K, eval_one, Complex.ofReal_one, one_mul]
  · intro c _
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply Continuous.continuousOn
    simp only [f, basisValue, CellBases.radialPoly, CellBases.heightPoly, CellPoly.eval, CellBox.refR,
      CellBox.refZ]
    fun_prop

def finiteOwnStrainRow (L : CellLayout) (k : ℝ) (φ : Fin 3 → CellPoly)
    (a b : Fin 3) (j l : ℕ) : ℂ :=
  let K := L.box
  let B := L.bases
  let P := φ a
  let half : Polynomial ℝ := C (1/2)
  if b = 0 then
    separatedMoment K.r₁ K.r₂ K.z₁ K.z₂ (fun i q => starRingEnd ℂ (P.coef i q))
      (fun i => radialPoly B j * X * (referenceRadialSlope K i + half * X * referenceRadial K i))
      (fun q => heightPoly B l * referenceHeight K q)
  else if b = 2 then
    separatedMoment K.r₁ K.r₂ K.z₁ K.z₂ (fun i q => starRingEnd ℂ (P.coef i q))
      (fun i => radialPoly B j * X * referenceRadial K i)
      (fun q => heightPoly B l * (referenceHeightSlope K q + half * X * referenceHeight K q))
  else finiteAngularRow L k φ a j l

theorem finiteOwnStrainRow_eq (L : CellLayout) (k : ℝ) (φ : Fin 3 → CellPoly)
    (a b : Fin 3) (j l : ℕ) :
    finiteOwnStrainRow L k φ a b j l = ownStrainRow L k φ a b j l := by
  unfold finiteOwnStrainRow
  split_ifs with hr hz
  · subst b
    rw [separatedMoment_eq, ownStrainRow]
    apply integral_congr_ae
    filter_upwards with p
    simp only [testGrad, frameWeight, ite_true]
    rw [CellBox.radialDeriv, CellRows.deriv_radial]
    simp only [CellRows.radialDerivative, CellPoly.eval, eval_mul, eval_add, eval_X, eval_C, referenceRadialSlope_eval,
      referenceRadial_eval, referenceHeight_eval, radialPoly_eval, heightPoly_eval,
      basisValue, map_sum, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, mul_add, add_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [Complex.ofReal_ofNat]
    ring
  · subst b
    rw [separatedMoment_eq, ownStrainRow]
    apply integral_congr_ae
    filter_upwards with p
    simp only [testGrad, frameWeight, hr, ite_false, ite_true]
    rw [CellBox.heightDeriv, CellRows.deriv_vertical]
    simp only [CellRows.verticalDerivative, CellPoly.eval, eval_mul, eval_add, eval_X, eval_C, referenceHeightSlope_eval,
      referenceRadial_eval, referenceHeight_eval, radialPoly_eval, heightPoly_eval,
      basisValue, map_sum, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [Complex.ofReal_ofNat]
    ring
  · exact ownAngular_eq L k φ a j l b hr hz

end
end AlpogeBuckmaster.Translation.AssemblyRows
