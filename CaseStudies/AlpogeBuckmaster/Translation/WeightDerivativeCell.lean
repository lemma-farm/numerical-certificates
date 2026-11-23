import Translation.WeightDerivativeJet
import Translation.PressureEvaluation
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CertCell.Instance Breakdown.CellCert.GivenFields
open Filter
open scoped ContDiff Topology
open private selector_eventually_eq from Translation.PressureEvaluation
noncomputable section

def nonOrigin : Set Space := {y | y ≠ 0}

theorem nonOrigin_open : IsOpen nonOrigin :=
  (isClosed_singleton (x := (0 : Space))).isOpen_compl

private def radiusSquare : ScalarJet :=
  ScalarJet.sum (Finset.univ : Finset (Fin 3)) fun i => (ScalarJet.coordinate i).pow 2

private theorem radiusSquare_value (y : Space) : radiusSquare.value y = ‖y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [radiusSquare,ScalarJet.sum,ScalarJet.pow_value,ScalarJet.coordinate,
    Real.norm_eq_abs,sq_abs]

private def radiusJet : ScalarJet := radiusSquare.sqrt

private theorem radiusJet_value (y : Space) : radiusJet.value y = ‖y‖ := by
  change Real.sqrt (radiusSquare.value y) = _
  rw [radiusSquare_value, Real.sqrt_sq (norm_nonneg _)]

private theorem radiusJet_sound : radiusJet.Sound nonOrigin := by
  apply ScalarJet.sqrt_sound (ScalarJet.sum_sound fun i _ =>
    ScalarJet.pow_sound (ScalarJet.coordinate_sound i _) 2)
  intro y hy
  change 0 < radiusSquare.value y
  rw [radiusSquare_value]
  exact sq_pos_of_pos (norm_pos_iff.mpr hy)

def radialJet (P : ChartParams) : ScalarJet :=
  radiusJet.mul ((radiusJet.add (ScalarJet.constant P.L0)).inv)

theorem radialJet_value (P : ChartParams) (y : Space) : (radialJet P).value y = chartT P y := by
  simp only [radialJet,ScalarJet.mul,ScalarJet.add,ScalarJet.inv,ScalarJet.constant,
    radiusJet_value,chartT,div_eq_mul_inv]

theorem radialJet_sound (P : ChartParams) (hL : 0 < P.L0) : (radialJet P).Sound nonOrigin := by
  apply ScalarJet.mul_sound radiusJet_sound
  apply ScalarJet.inv_sound (ScalarJet.add_sound radiusJet_sound (ScalarJet.constant_sound _ _))
  intro y _
  change radiusJet.value y+P.L0 ≠ 0
  rw [radiusJet_value]
  positivity

def heightJet (upper : Bool) : ScalarJet :=
  let z := (ScalarJet.coordinate 2).mul radiusJet.inv
  if upper then z else (ScalarJet.constant (-1)).mul z

theorem heightJet_value (upper : Bool) (y : Space) :
    (heightJet upper).value y = if upper then heightRatio y else -heightRatio y := by
  cases upper <;>
    simp [heightJet,ScalarJet.coordinate,ScalarJet.mul,ScalarJet.inv,ScalarJet.constant,
      radiusJet_value,heightRatio,div_eq_mul_inv]

theorem heightJet_sound (upper : Bool) : (heightJet upper).Sound nonOrigin := by
  have z : ((ScalarJet.coordinate 2).mul radiusJet.inv).Sound nonOrigin :=
    ScalarJet.mul_sound (ScalarJet.coordinate_sound _ _)
      (ScalarJet.inv_sound radiusJet_sound fun y hy => by rw [radiusJet_value]; exact norm_ne_zero_iff.mpr hy)
  cases upper
  · exact ScalarJet.mul_sound (ScalarJet.constant_sound _ _) z
  · exact z

private def polynomialJet (p : MvPolynomial (Fin 2) ℂ) (a b : ScalarJet) : ScalarJet :=
  ScalarJet.sum p.support fun k =>
    (ScalarJet.constant (p.coeff k).re).mul ((a.pow (k 0)).mul (b.pow (k 1)))

private theorem polynomialJet_value (p : MvPolynomial (Fin 2) ℂ) (a b : ScalarJet) (y : Space) :
    (polynomialJet p a b).value y = (MvPolynomial.eval ![(a.value y : ℂ),(b.value y : ℂ)] p).re := by
  conv_rhs => rw [p.as_sum,map_sum,Complex.re_sum]
  simp only [polynomialJet,ScalarJet.sum,ScalarJet.mul,ScalarJet.constant,ScalarJet.pow_value]
  apply Finset.sum_congr rfl
  intro k _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have eq : ((a.value y : ℂ) ^ k 0) * ((b.value y : ℂ) ^ k 1) =
      ((a.value y ^ k 0 * b.value y ^ k 1 : ℝ) : ℂ) := by simp only [Complex.ofReal_mul,Complex.ofReal_pow]
  rw [eq]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private theorem polynomialJet_sound (p : MvPolynomial (Fin 2) ℂ)
    {a b : ScalarJet} {U : Set Space} (ha : a.Sound U) (hb : b.Sound U) :
    (polynomialJet p a b).Sound U :=
  ScalarJet.sum_sound fun _ _ => ScalarJet.mul_sound (ScalarJet.constant_sound _ _)
    (ScalarJet.mul_sound (ScalarJet.pow_sound ha _) (ScalarJet.pow_sound hb _))

/-- Finite differentiation of a specified decoded weight polynomial. The
analytic extension remains smooth at poles and at plane points of nonzero
radius, independent of which half supplied its polynomial. -/
def scalarCell (P : ChartParams) (S : ChartScalar) (upper : Bool) (i j : ℕ) : ScalarJet :=
  let t := radialJet P
  let x := heightJet upper
  let decay := ((ScalarJet.constant 1).add ((ScalarJet.constant (-1)).mul t)).pow S.decay
  decay.mul (polynomialJet ((if upper then S.upper else S.lower).piece i j) t x)

theorem scalarCell_value (P : ChartParams) (S : ChartScalar) (upper : Bool) (i j : ℕ) (y : Space) :
    (scalarCell P S upper i j).value y =
      (1-chartT P y)^S.decay * (MvPolynomial.eval
        ![(chartT P y : ℂ),((if upper then heightRatio y else -heightRatio y : ℝ) : ℂ)]
        ((if upper then S.upper else S.lower).piece i j)).re := by
  simp [scalarCell, ScalarJet.mul,ScalarJet.add,ScalarJet.constant,polynomialJet_value,
    radialJet_value,heightJet_value,sub_eq_add_neg]

theorem scalarCell_sound (P : ChartParams) (S : ChartScalar) (upper : Bool) (i j : ℕ)
    (hL : 0 < P.L0) : (scalarCell P S upper i j).Sound nonOrigin := by
  have t := radialJet_sound P hL
  exact ScalarJet.mul_sound
    (ScalarJet.pow_sound (ScalarJet.add_sound (ScalarJet.constant_sound _ _)
      (ScalarJet.mul_sound (ScalarJet.constant_sound _ _) t)) _)
    (polynomialJet_sound _ t (heightJet_sound upper))

def upperSide (y : Space) : Bool := decide (0 ≤ y 2)

def selectedHalf (S : ChartScalar) (y : Space) : Spline :=
  if upperSide y then S.upper else S.lower

def selectedHeight (y : Space) : ℝ := (heightJet (upperSide y)).value y

def selectedCell (P : ChartParams) (S : ChartScalar) (y : Space) : ScalarJet :=
  let V := selectedHalf S y
  scalarCell P S (upperSide y) (cellIndex V.mesh.tBreaks (chartT P y))
    (cellIndex V.mesh.xBreaks (selectedHeight y))

theorem selectedCell_value (P : ChartParams) (S : ChartScalar) (y : Space) :
    (selectedCell P S y).value y = S.eval P y := by
  simp only [selectedCell, scalarCell_value, selectedHalf, selectedHeight, heightJet_value, upperSide,
    decide_eq_true_eq]
  by_cases h : 0 ≤ y 2 <;> simp [h,ChartScalar.eval,Spline.evalHalf]

def AwayFromWeightCuts (P : ChartParams) (S : ChartScalar) (y : Space) : Prop :=
  y 2 ≠ 0 ∧ chartT P y ∉ ((selectedHalf S y).mesh.tBreaks.drop 1).dropLast ∧
    selectedHeight y ∉ ((selectedHalf S y).mesh.xBreaks.drop 1).dropLast

theorem selectedCell_locally_constant (P : ChartParams) (S : ChartScalar) (y : Space)
    (hL : 0 < P.L0) (hy : y ≠ 0) (away : AwayFromWeightCuts P S y) :
    selectedCell P S =ᶠ[𝓝 y] fun _ => selectedCell P S y := by
  let V := selectedHalf S y
  have ht : ContinuousAt (chartT P) y := by
    rw [← funext (radialJet_value P)]
    exact ((radialJet_sound P hL).smooth y hy).continuousAt
  have hx : ContinuousAt (heightJet (upperSide y)).value y :=
    ((heightJet_sound (upperSide y)).smooth y hy).continuousAt
  have zcont : ContinuousAt (fun z : Space => z 2) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.continuousAt
  have side : upperSide =ᶠ[𝓝 y] fun _ => upperSide y := by
    rcases lt_or_gt_of_ne away.1 with h | h
    · filter_upwards [zcont.tendsto.eventually (gt_mem_nhds h)] with z hz
      simp [upperSide,h.not_ge,(show z 2 < 0 from hz).not_ge]
    · filter_upwards [zcont.tendsto.eventually (lt_mem_nhds h)] with z hz
      simp [upperSide,h.le,(show 0 < z 2 from hz).le]
  have sameT := (selector_eventually_eq V.mesh.tBreaks away.2.1).comp_tendsto ht.tendsto
  have sameX := (selector_eventually_eq V.mesh.xBreaks away.2.2).comp_tendsto hx.tendsto
  filter_upwards [side,sameT,sameX] with z hz hT hX
  change cellIndex V.mesh.tBreaks (chartT P z) = cellIndex V.mesh.tBreaks (chartT P y) at hT
  change cellIndex V.mesh.xBreaks ((heightJet (upperSide y)).value z) =
    cellIndex V.mesh.xBreaks (selectedHeight y) at hX
  change upperSide z = upperSide y at hz
  have hV : selectedHalf S z = V := by simp only [selectedHalf,V,hz]
  have hZ : selectedHeight z = (heightJet (upperSide y)).value z := by simp only [selectedHeight,hz]
  change scalarCell P S (upperSide z) (cellIndex (selectedHalf S z).mesh.tBreaks (chartT P z))
    (cellIndex (selectedHalf S z).mesh.xBreaks (selectedHeight z)) =
    scalarCell P S (upperSide y) (cellIndex V.mesh.tBreaks (chartT P y))
      (cellIndex V.mesh.xBreaks (selectedHeight y))
  rw [hz,hV,hZ,hT,hX]

theorem scalar_eval_locally (P : ChartParams) (S : ChartScalar) (y : Space)
    (hL : 0 < P.L0) (hy : y ≠ 0) (away : AwayFromWeightCuts P S y) :
    S.eval P =ᶠ[𝓝 y] (selectedCell P S y).value := by
  filter_upwards [selectedCell_locally_constant P S y hL hy away] with z hz
  rw [← selectedCell_value P S z,show selectedCell P S z = selectedCell P S y from hz]

theorem selectedCell_first (P : ChartParams) (S : ChartScalar) (y : Space)
    (hL : 0 < P.L0) (hy : y ≠ 0) (away : AwayFromWeightCuts P S y) (u : Space) :
    fderiv ℝ (S.eval P) y u = (selectedCell P S y).first y u := by
  rw [(scalar_eval_locally P S y hL hy away).fderiv_eq]
  exact (scalarCell_sound P S _ _ _ hL).fderiv hy u

theorem selectedCell_second (P : ChartParams) (S : ChartScalar) (y : Space)
    (hL : 0 < P.L0) (hy : y ≠ 0) (away : AwayFromWeightCuts P S y) (u v : Space) :
    iteratedFDeriv ℝ 2 (S.eval P) y ![v,u] = (selectedCell P S y).second y u v := by
  have same := (scalar_eval_locally P S y hL hy away).iteratedFDeriv (𝕜 := ℝ) 2
  rw [same.eq_of_nhds]
  exact (scalarCell_sound P S _ _ _ hL).iteratedFDeriv nonOrigin_open hy u v

end
end AlpogeBuckmaster.Translation.WeightEnclosure
