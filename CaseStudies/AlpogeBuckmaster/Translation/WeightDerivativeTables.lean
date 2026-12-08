import Translation.WeightDerivativeCell
import Translation.WeightEnclosureNonnegative

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CellCert.GivenFields
open NumericalCertificates RealNode ComplexNode Splines PlaneJoins
open scoped ContDiff
noncomputable section

private def tablePolynomial (c : Tensor (Coeffs nt nx dt dx)) (i j : ℕ)
    (a b : ScalarJet) : ScalarJet :=
  if hi : i < nt then if hj : j < nx then
    ScalarJet.sum (Finset.univ : Finset (Fin (dt+1))) fun p =>
      ScalarJet.sum (Finset.univ : Finset (Fin (dx+1))) fun q =>
        (ScalarJet.constant (c (coeffCoord ⟨i,hi⟩ ⟨j,hj⟩ p q)).re).mul
          ((a.pow p.val).mul (b.pow q.val))
  else ScalarJet.constant 0 else ScalarJet.constant 0

private theorem tablePolynomial_value (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (i j : ℕ) (a b : ScalarJet) (y : Space) :
    (tablePolynomial c i j a b).value y =
      (MvPolynomial.eval ![(a.value y : ℂ),(b.value y : ℂ)] ((decodeHalf t x c).piece i j)).re := by
  by_cases hi : i < nt <;> by_cases hj : j < nx
  all_goals
    simp only [tablePolynomial,decodeHalf,hi,hj,dite_true,dite_false,ScalarJet.constant,
      ScalarJet.sum,ScalarJet.mul,ScalarJet.pow_value,map_zero,Complex.zero_re,map_sum,map_mul,map_pow,
      MvPolynomial.eval_C,MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  have eq : ((a.value y : ℂ) ^ p.val) * ((b.value y : ℂ) ^ q.val) =
      ((a.value y ^ p.val * b.value y ^ q.val : ℝ) : ℂ) := by simp only [Complex.ofReal_mul,Complex.ofReal_pow]
  rw [mul_assoc,eq]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private theorem tablePolynomial_sound (c : Tensor (Coeffs nt nx dt dx)) (i j : ℕ)
    {a b : ScalarJet} {U : Set Space} (ha : a.Sound U) (hb : b.Sound U) :
    (tablePolynomial c i j a b).Sound U := by
  unfold tablePolynomial
  split
  · split
    · exact ScalarJet.sum_sound fun p _ => ScalarJet.sum_sound fun q _ =>
        ScalarJet.mul_sound (ScalarJet.constant_sound _ _) (ScalarJet.mul_sound
          (ScalarJet.pow_sound ha _) (ScalarJet.pow_sound hb _))
    · exact ScalarJet.constant_sound _ _
  · exact ScalarJet.constant_sound _ _

def tableCell (P : ChartParams) (decay : ℕ) (upper : Bool)
    (c : Tensor (Coeffs nt nx dt dx)) (i j : ℕ) : ScalarJet :=
  let a := radialJet P
  let b := heightJet upper
  let d := ((ScalarJet.constant 1).add ((ScalarJet.constant (-1)).mul a)).pow decay
  d.mul (tablePolynomial c i j a b)

theorem tableCell_sound (P : ChartParams) (decay : ℕ) (upper : Bool)
    (c : Tensor (Coeffs nt nx dt dx)) (i j : ℕ) (hL : 0 < P.L0) :
    (tableCell P decay upper c i j).Sound nonOrigin := by
  have t := radialJet_sound P hL
  exact ScalarJet.mul_sound
    (ScalarJet.pow_sound (ScalarJet.add_sound (ScalarJet.constant_sound _ _)
      (ScalarJet.mul_sound (ScalarJet.constant_sound _ _) t)) _)
    (tablePolynomial_sound _ _ _ t (heightJet_sound upper))

/-- Evaluate a branch jet from the exact scalar slots read by the joined weight decoder. -/
def packedCell (P : ChartParams) (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (upper : Bool) (i j : ℕ) : ScalarJet :=
  let a := scalarTables s w
  if upper then tableCell P decay true (a.get (.next (.next (.next .here)))) i j
  else tableCell P decay false (a.get (.next (.next (.next (.next .here))))) i j

theorem packedCell_value (P : ChartParams) (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (upper : Bool) (i j : ℕ) :
    (packedCell P s w decay upper i j).value =
      (scalarCell P (decodeScalar s decay w) upper i j).value := by
  funext y
  let tab := scalarTables s w
  rw [scalar_decode_eq s w decay, scalarCell_value]
  cases upper <;> simp only [packedCell, tableCell, ScalarJet.mul, ScalarJet.add, ScalarJet.constant,
    ScalarJet.pow_value, PlaneJoins.decode, ite_true, Bool.false_eq_true, ite_false]
  · rw [tablePolynomial_value (tab.get .here) (tab.get (.next (.next .here)))]
    simp only [radialJet_value,heightJet_value,Bool.false_eq_true,ite_false,neg_one_mul,sub_eq_add_neg]
    rfl
  · rw [tablePolynomial_value (tab.get .here) (tab.get (.next .here))]
    simp only [radialJet_value,heightJet_value,ite_true,neg_one_mul,sub_eq_add_neg]
    rfl

theorem packedCell_sound (P : ChartParams) (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (upper : Bool) (i j : ℕ) (hL : 0 < P.L0) :
    (packedCell P s w decay upper i j).Sound nonOrigin := by
  cases upper
  · exact tableCell_sound P decay false _ i j hL
  · exact tableCell_sound P decay true _ i j hL

/-- Select a table cell with the same chart and ownership rules as the paper. -/
def packedSelectedCell (P : ChartParams) (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (y : Space) : ScalarJet :=
  let V := selectedHalf (decodeScalar s decay w) y
  packedCell P s w decay (upperSide y) (cellIndex V.mesh.tBreaks (chartT P y))
    (cellIndex V.mesh.xBreaks (selectedHeight y))

theorem packedSelectedCell_value (P : ChartParams) (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (y : Space) :
    (packedSelectedCell P s w decay y).value = (selectedCell P (decodeScalar s decay w) y).value :=
  packedCell_value P s w decay _ _ _

theorem packedSelectedCell_eval (P : ChartParams) (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (y : Space) :
    (packedSelectedCell P s w decay y).value y = (decodeScalar s decay w).eval P y := by
  rw [packedSelectedCell_value,selectedCell_value]

theorem packedSelectedCell_sound (P : ChartParams) (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (y : Space) (hL : 0 < P.L0) :
    (packedSelectedCell P s w decay y).Sound nonOrigin :=
  packedCell_sound P s w decay _ _ _ hL

private def radialSlice (decay : ℕ) (c : Tensor (Coeffs nt nx dt dx)) (i j : ℕ) (x : ℝ) : ScalarJet :=
  let t := ScalarJet.coordinate 0
  let d := ((ScalarJet.constant 1).add ((ScalarJet.constant (-1)).mul t)).pow decay
  d.mul (tablePolynomial c i j t (ScalarJet.constant x))

/-- Use the radial chart variable itself for the first-row slope at the
origin. This polynomial jet does not divide by the physical radius. -/
def packedRadialSlice (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (upper : Bool) (i j : ℕ) (x : ℝ) : ScalarJet :=
  let a := scalarTables s w
  if upper then radialSlice decay (a.get (.next (.next (.next .here)))) i j x
  else radialSlice decay (a.get (.next (.next (.next (.next .here))))) i j x

theorem packedRadialSlice_value (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (upper : Bool) (i j : ℕ) (x : ℝ) (y : Space) :
    (packedRadialSlice s w decay upper i j x).value y =
      (1-y 0)^decay * (MvPolynomial.eval ![(y 0 : ℂ),(x : ℂ)]
        ((if upper then (decodeScalar s decay w).upper else (decodeScalar s decay w).lower).piece i j)).re := by
  let tab := scalarTables s w
  rw [scalar_decode_eq s w decay]
  cases upper <;> simp only [packedRadialSlice,radialSlice,ScalarJet.mul,ScalarJet.add,ScalarJet.constant,
    ScalarJet.pow_value, PlaneJoins.decode,ite_true,Bool.false_eq_true,ite_false]
  · rw [tablePolynomial_value (tab.get .here) (tab.get (.next (.next .here)))]
    simp only [ScalarJet.coordinate,neg_one_mul,sub_eq_add_neg]
    rfl
  · rw [tablePolynomial_value (tab.get .here) (tab.get (.next .here))]
    simp only [ScalarJet.coordinate,neg_one_mul,sub_eq_add_neg]
    rfl

theorem packedRadialSlice_sound (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (upper : Bool) (i j : ℕ) (x : ℝ) : (packedRadialSlice s w decay upper i j x).Sound Set.univ := by
  have cell {nt nx dt dx : ℕ} (c : Tensor (Coeffs nt nx dt dx)) : (radialSlice decay c i j x).Sound Set.univ := by
    have t := ScalarJet.coordinate_sound 0 Set.univ
    exact ScalarJet.mul_sound
      (ScalarJet.pow_sound (ScalarJet.add_sound (ScalarJet.constant_sound _ _)
        (ScalarJet.mul_sound (ScalarJet.constant_sound _ _) t)) _)
      (tablePolynomial_sound _ _ _ t (ScalarJet.constant_sound _ _))
  cases upper
  · exact cell _
  · exact cell _

end
end AlpogeBuckmaster.Translation.WeightEnclosure
