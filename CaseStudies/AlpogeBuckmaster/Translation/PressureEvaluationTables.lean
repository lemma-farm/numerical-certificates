import Translation.PressureEvaluation

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode PlaneJoins
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (Spline cellIndex heightRatio)
open private injective_key from Translation.PressureShape
open private weightAt from Translation.PressureEvaluation
noncomputable section

/-- The cell selector counts at most all the interior knots. The two outside
pieces extend to the ends, so this index is also valid at mesh boundaries. -/
def selected {n : ℕ} (knots : Fin (n+2) → ℝ) (v : ℝ) : Fin (n+1) :=
  ⟨cellIndex (List.ofFn knots) v, by
    unfold cellIndex
    have b := List.length_filter_le (p := fun b : ℝ => decide (b ≤ v)) ((List.ofFn knots).drop 1).dropLast
    simp only [List.length_dropLast,List.length_drop,List.length_ofFn] at b
    omega⟩

def radialCell (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (t : ℝ) : Fin f.nt :=
  selected (radialKnots f off w ∘ vecCoord) t

def heightCell (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (x : ℝ) : Fin f.nx :=
  selected (heightKnots f off w ∘ vecCoord) x

/-- Evaluate one of the decoded pressure polynomials directly from its finite
coefficient table. -/
def cellValue (f : FieldLayout) (c : Tensor (FieldCoeffs f)) (i : Fin f.nt) (j : Fin f.nx)
    (t x : ℝ) : ℂ :=
  ∑ p : Fin (f.dt+1), ∑ q : Fin (f.dx+1),
    c (coeffCoord i j p q) * ((t : ℂ)^p.val * (x : ℂ)^q.val)

def cellPartialT (f : FieldLayout) (c : Tensor (FieldCoeffs f)) (i : Fin f.nt) (j : Fin f.nx)
    (t x : ℝ) : ℂ :=
  ∑ p : Fin (f.dt+1), ∑ q : Fin (f.dx+1),
    c (coeffCoord i j p q) * ((p.val : ℂ) * (t : ℂ)^(p.val-1) * (x : ℂ)^q.val)

def cellPartialX (f : FieldLayout) (c : Tensor (FieldCoeffs f)) (i : Fin f.nt) (j : Fin f.nx)
    (t x : ℝ) : ℂ :=
  ∑ p : Fin (f.dt+1), ∑ q : Fin (f.dx+1),
    c (coeffCoord i j p q) * ((t : ℂ)^p.val * (q.val : ℂ) * (x : ℂ)^(q.val-1))

theorem spline_piece_eq_cellValue (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n))
    (k : Fin f.count) (i : Fin f.nt) (j : Fin f.nx) (t x : ℝ) :
    MvPolynomial.eval ![(t : ℂ),(x : ℂ)] ((splineAt f off w k).piece i.val j.val) =
      cellValue f (coefficients f off k w) i j t x := by
  simp only [splineAt,decodeHalf,i.isLt,j.isLt,↓reduceDIte,cellValue,map_sum,map_mul,map_pow,
    MvPolynomial.eval_C,MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_assoc _ _ _

theorem spline_eq_cellValue (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n))
    (k : Fin f.count) (t x : ℝ) :
    (splineAt f off w k).evalHalf t x =
      cellValue f (coefficients f off k w) (radialCell f off w t) (heightCell f off w x) t x :=
  spline_piece_eq_cellValue f off w k (radialCell f off w t) (heightCell f off w x) t x

/-- The polynomial slope is the finite sum of the two termwise partial
derivatives, applied to the chart slopes. -/
theorem cellValue_hasDerivAt (f : FieldLayout) (c : Tensor (FieldCoeffs f))
    (i : Fin f.nt) (j : Fin f.nx) {t x : ℝ → ℝ} {dt dx u : ℝ}
    (ht : HasDerivAt t dt u) (hx : HasDerivAt x dx u) :
    HasDerivAt (fun v => cellValue f c i j (t v) (x v))
      ((dt : ℂ)*cellPartialT f c i j (t u) (x u) +
        (dx : ℂ)*cellPartialX f c i j (t u) (x u)) u := by
  let term (p : Fin (f.dt+1)) (q : Fin (f.dx+1)) :=
    ((ht.ofReal_comp.fun_pow p.val).mul (hx.ofReal_comp.fun_pow q.val)).const_mul (c (coeffCoord i j p q))
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun p _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun q _ => term p q
  convert h using 1
  · rfl
  · simp only [cellPartialT,cellPartialX,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- This evaluator performs a finite sum over the packed key table, with
one pair of chart cells shared by its keys. -/
def fieldValue (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (P : ShapeParams) (σ : ℝ)
    (y : Space) : ℝ :=
  let t := chartCoord P y
  let x := heightRatio y
  let i := radialCell f off w t
  let j := heightCell f off w x
  (∑ k : Fin f.count, keyPhase P (f.key k).paperKey σ y *
    (weightAt P (amplitudeAt f off w k) y *
      cellValue f (coefficients f off k w) i j t x)).re

theorem fieldValue_eq (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (P : ShapeParams) (σ : ℝ)
    (y : Space) : fieldValue f off w P σ y = shapePressure P (fieldData f off w) σ y := by
  unfold fieldValue shapePressure
  change Complex.re (∑ k : Fin f.count, _) =
    (∑ κ ∈ keySet f, pressureKeyValue P κ ((fieldData f off w).amp κ) σ y).re
  rw [keySet,Finset.sum_image (fun _ _ _ _ e => injective_key f e)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fieldData_amplitude]
  change _ = keyPhase P (f.key k).paperKey σ y *
    (weightAt P (amplitudeAt f off w k) y * (splineAt f off w k).evalHalf (chartCoord P y) (heightRatio y))
  rw [spline_eq_cellValue]

def pressureValue (s : Layout k) (w : Tensor (Data s)) (R : ProfileShapeEntry k)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) : ℝ :=
  fieldValue (s.field 0) (s.offset 0) w (R.paramsAt q) σ y +
    ∑ i : Fin k, q i * fieldValue (s.field i.succ) (s.offset i.succ) w (R.paramsAt q) σ y

/-- The affine pressure assembled from the finite tables is the paper's
decoded pressure at every point and parameter. -/
theorem pressureValue_eq (s : Layout k) (w : Tensor (Data s)) (R : ProfileShapeEntry k)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) :
    pressureValue s w R q σ y = (decode s w).pressure R q σ y := by
  simp only [pressureValue,fieldValue_eq,PressureShapeEntry.pressure,decode]


/-- The canonical Fréchet derivative of the finite field evaluator is the
paper's derivative, including where Mathlib's total derivative is zero. -/
theorem fieldValue_fderiv_eq (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (P : ShapeParams)
    (σ : ℝ) (y : Space) :
    fderiv ℝ (fieldValue f off w P σ) y =
      fderiv ℝ (shapePressure P (fieldData f off w) σ) y := by
  rw [funext (fieldValue_eq f off w P σ)]

theorem pressureValue_fderiv_eq (s : Layout k) (w : Tensor (Data s)) (R : ProfileShapeEntry k)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) :
    fderiv ℝ (pressureValue s w R q σ) y =
      fderiv ℝ ((decode s w).pressure R q σ) y := by
  rw [funext (pressureValue_eq s w R q σ)]

end
end AlpogeBuckmaster.Translation.PressureShape
