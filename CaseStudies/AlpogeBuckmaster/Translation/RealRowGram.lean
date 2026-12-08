import Translation.RowGram

namespace AlpogeBuckmaster.Translation.RealRowGram
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis MeasureTheory
open CellPolynomials

noncomputable section

variable {n rows : ℕ}

def scaledTest (R : RowValues n rows) (a : Fin rows) (c : Fin 3) : CellPoly :=
  (R.testField (R.cellOf a) (R.labelOf a) (R.testOf a) c).scale (rowPartFactor (R.realPart a))

/-- The zero harmonic contributes on both reflected half-cells without averaging a real part. -/
def harmonicWeight (ι : ℤ × ℤ) : ℝ :=
  if ι = 0 then 4 * Real.pi else 2 * Real.pi

/-- Real generator Gram from exact cylindrical coefficient contractions. -/
def finiteGram (R : RowValues n rows) (box : Fin n → CellBox) : Matrix (Fin rows) (Fin rows) ℝ :=
  fun a b => if R.cellOf a = R.cellOf b ∧ R.labelOf a = R.labelOf b then
    harmonicWeight (R.labelOf a) *
      (∑ c : Fin 3, polynomialPairing (box (R.cellOf a)) (scaledTest R b c) (scaledTest R a c)).re
    else 0

/-- The analytic pairing uses volume in Cartesian coordinates. This condition is its
cylindrical integral after the time and angle averages and reflection. -/
def PairingReduction (R : RowValues n rows) (box : Fin n → CellBox) (m : ℕ) : Prop :=
  ∀ a b, R.fieldPairingMatrix box m a b =
    if R.cellOf a = R.cellOf b ∧ R.labelOf a = R.labelOf b then
      harmonicWeight (R.labelOf a) * (∫ p in (box (R.cellOf a)).rect,
        p.1 * (∑ c : Fin 3, (scaledTest R b c).eval (box (R.cellOf a)) p *
          starRingEnd ℂ ((scaledTest R a c).eval (box (R.cellOf a)) p)).re)
    else 0

theorem finiteGram_eq (R : RowValues n rows) (box : Fin n → CellBox) (m : ℕ)
    (hbox : ∀ K, IsCellBox (box K)) (h : PairingReduction R box m) :
    finiteGram R box = R.fieldPairingMatrix box m := by
  ext a b
  rw [h a b, finiteGram]
  split_ifs with hab
  swap
  · rfl
  congr 1
  let K := box (R.cellOf a)
  let f (c : Fin 3) (p : ℝ × ℝ) : ℂ :=
    (p.1 : ℂ) * ((scaledTest R b c).eval K p * starRingEnd ℂ ((scaledTest R a c).eval K p))
  have hc (c : Fin 3) : Continuous (f c) := by
    simp only [f, CellPoly.eval, CellBox.refR, CellBox.refZ]
    fun_prop
  have hi (c : Fin 3) : IntegrableOn (f c) K.rect :=
    (hc c).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hs : IntegrableOn (fun p => ∑ c : Fin 3, f c p) K.rect :=
    (continuous_finsetSum _ fun c _ => hc c).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  simp_rw [polynomialPairing_eq _ (hbox _)]
  change (∑ c : Fin 3, ∫ p in K.rect, f c p).re = _
  rw [← integral_finsetSum _ (fun c _ => hi c)]
  change Complex.reCLM (∫ p in K.rect, ∑ c : Fin 3, f c p) = _
  rw [← Complex.reCLM.integral_comp_comm hs]
  apply integral_congr_ae
  filter_upwards with p
  simp [f, K, ← Finset.mul_sum, Complex.mul_re]

end
end AlpogeBuckmaster.Translation.RealRowGram
