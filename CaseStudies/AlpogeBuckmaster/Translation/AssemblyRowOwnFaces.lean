import Translation.AssemblyRowOwnMoments

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open Breakdown.CertCell.CellCalculus
open MeasureTheory Polynomial
noncomputable section

private def faceTestPoly (S : FaceSegment) (d : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (d+1), monomial i (S.testCoef d i)

@[simp] private theorem faceTestPoly_eval (S : FaceSegment) (d : ℕ) (x : ℝ) :
    (faceTestPoly S d).eval x = S.test d x := by
  simp [faceTestPoly, FaceSegment.test, eval_finsetSum]

private def stripAxis (S : FaceSegment) (base slope : Polynomial ℝ) : Polynomial ℝ :=
  C (1 / (S.level - S.other)) * base +
    (X - C S.other) * C ((S.level - S.other)⁻¹) * slope

@[simp] private theorem stripAxis_eval (S : FaceSegment) (base slope : Polynomial ℝ) (x : ℝ) :
    (stripAxis S base slope).eval x =
      (1 / (S.level - S.other)) * base.eval x +
        (x - S.other) / (S.level - S.other) * slope.eval x := by
  simp [stripAxis, div_eq_mul_inv]

/-- The side strips use each supplied face test polynomial and the stored cell test.
Pressure and gradient rows differ only in their component and sign. -/
def finiteSideTestMoment (K : CellBox) (S : FaceSegment) (P : CellPoly) (d : ℕ) : ℂ :=
  edgeSign S.level S.other * if S.radial then
    separatedMoment (min S.level S.other) (max S.level S.other) S.lo S.hi P.coef
      (fun i => stripAxis S (referenceRadial K i) (referenceRadialSlope K i))
      (fun j => referenceHeight K j * faceTestPoly S d)
  else
    separatedMoment S.lo S.hi (min S.level S.other) (max S.level S.other) P.coef
      (fun i => referenceRadial K i * faceTestPoly S d)
      (fun j => stripAxis S (referenceHeight K j) (referenceHeightSlope K j))

theorem finiteSideTestMoment_eq (K : CellBox) (S : FaceSegment) (P : CellPoly) (d : ℕ) :
    finiteSideTestMoment K S P d = sideTestMoment S (P.eval K) d := by
  cases hr : S.radial
  · simp only [finiteSideTestMoment, sideTestMoment, FaceSegment.moment, hr, Bool.false_eq_true,
      ite_false, heightStripMoment, one_mul]
    rw [separatedMoment_eq]
    apply congrArg (fun z : ℂ => edgeSign S.level S.other * z)
    apply integral_congr_ae
    filter_upwards with p
    rw [CellBox.heightDeriv, CellRows.deriv_vertical]
    simp only [CellRows.verticalDerivative, CellPoly.eval, stripAxis_eval, eval_mul, referenceRadial_eval,
      referenceHeight_eval, referenceHeightSlope_eval, faceTestPoly_eval, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum, add_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · simp only [finiteSideTestMoment, sideTestMoment, FaceSegment.moment, hr, ite_true, radialStripMoment]
    rw [separatedMoment_eq]
    apply congrArg (fun z : ℂ => edgeSign S.level S.other * z)
    apply integral_congr_ae
    filter_upwards with p
    rw [CellBox.radialDeriv, CellRows.deriv_radial]
    simp only [CellRows.radialDerivative, CellPoly.eval, stripAxis_eval, eval_mul, referenceRadial_eval,
      referenceHeight_eval, referenceRadialSlope_eval, faceTestPoly_eval, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum, add_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

def finiteSideGradRow (L : CellLayout) (φ : Fin 3 → CellPoly) (s : Fin L.segCount)
    (a : Fin 3) (d : ℕ) : ℂ :=
  let S := L.segment s
  (-edgeSign S.level S.other) * (if S.radial then (S.level : ℂ) else 1) *
    starRingEnd ℂ (finiteSideTestMoment L.box S (φ a) d)

def finiteSidePresRow (L : CellLayout) (φ : Fin 3 → CellPoly) (s : Fin L.presCount)
    (d : ℕ) : ℂ :=
  let S := L.presSegment s
  edgeSign S.level S.other * (if S.radial then (S.level : ℂ) else 1) *
    starRingEnd ℂ (finiteSideTestMoment L.box S (φ (if S.radial then 0 else 2)) d)

theorem finiteSideGradRow_eq (L : CellLayout) (φ : Fin 3 → CellPoly) (s : Fin L.segCount)
    (a : Fin 3) (d : ℕ) :
    finiteSideGradRow L φ s a d = sideGradRow L φ s a d := by
  simp only [finiteSideGradRow, sideGradRow, finiteSideTestMoment_eq]

theorem finiteSidePresRow_eq (L : CellLayout) (φ : Fin 3 → CellPoly) (s : Fin L.presCount)
    (d : ℕ) :
    finiteSidePresRow L φ s d = sidePresRow L φ s d := by
  simp only [finiteSidePresRow, sidePresRow, finiteSideTestMoment_eq]

end
end AlpogeBuckmaster.Translation.AssemblyRows
