import Translation.VelocityFrame
import Translation.VelocityProductCalculus
import Translation.WeightDerivativeCell

namespace AlpogeBuckmaster.Translation.VelocityChart

open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Filter
open Breakdown.CellCert.GivenFields (radialVec)
open private line_deriv line_zero from Translation.WeightDerivativeJet
open WeightEnclosure (ScalarJet nonOrigin nonOrigin_open)
open VelocityProduct (Jet)
open scoped Topology ContDiff
open private radiusSquare radiusSquare_value radiusJet radiusJet_value radiusJet_sound
  from Translation.WeightDerivativeCell
open private polarVecQ_eq azimVecQ_eq from Translation.VelocityFrame

noncomputable section

private def unitJet (i : Fin 3) : ScalarJet :=
  (ScalarJet.coordinate i).mul radiusJet.inv

private theorem unitJet_sound (i : Fin 3) : (unitJet i).Sound nonOrigin :=
  ScalarJet.mul_sound (ScalarJet.coordinate_sound i _)
    (ScalarJet.inv_sound radiusJet_sound fun y hy => by
      rw [radiusJet_value]
      exact norm_ne_zero_iff.mpr hy)

private theorem unitJet_value (i : Fin 3) (y : Space) :
    (unitJet i).value y = radialVec y i := by
  simp [unitJet, ScalarJet.coordinate, ScalarJet.mul, ScalarJet.inv, radiusJet_value,
    radialVec, div_eq_mul_inv]

private def component (i j : Fin 3) : ScalarJet :=
  let A := unitJet i
  let P := ((unitJet 2).mul A).add (ScalarJet.constant (if i = 2 then -1 else 0))
  let Z :=
    (![ (ScalarJet.constant (-1)).mul (unitJet 1), unitJet 0, ScalarJet.constant 0 ] :
      Fin 3 → ScalarJet) i
  ![A,P,Z] j

private theorem component_sound (i j : Fin 3) : (component i j).Sound nonOrigin := by
  unfold component
  fin_cases j
  · exact unitJet_sound i
  · exact ScalarJet.add_sound (ScalarJet.mul_sound (unitJet_sound 2) (unitJet_sound i))
      (ScalarJet.constant_sound _ _)
  · fin_cases i
    · exact ScalarJet.mul_sound (ScalarJet.constant_sound _ _) (unitJet_sound 1)
    · exact unitJet_sound 0
    · exact ScalarJet.constant_sound _ _

private theorem component_value (i j : Fin 3) (y : Space) :
    (component i j).value y = frame y i j := by
  fin_cases j <;>
    fin_cases i <;>
    simp [component, frame, ScalarJet.add, ScalarJet.mul, ScalarJet.constant, unitJet_value,
      polarVecQ_eq, azimVecQ_eq, pow_two, sub_eq_add_neg, Fin.reduceFinMk]

theorem frame_contDiffAt (y : Space) (hy : y ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ 2 (fun z => frame z i j) y := by
  rw [show (fun z => frame z i j) = (component i j).value from funext (fun z => (component_value i j z).symm)]
  exact (component_sound i j).smooth y hy

private theorem jetFromScalar {J : ScalarJet} (hJ : J.Sound nonOrigin)
    {y : Space} (hy : y ≠ 0) (v w : Space) :
    Jet.atPoint J.value y v w = ⟨J.value y, J.first y v, J.first y w, J.second y w v⟩ := by
  have eq : (fun z => fderiv ℝ J.value z w) =ᶠ[𝓝 y] fun z => J.first z w := by
    filter_upwards [nonOrigin_open.mem_nhds hy] with z hz using hJ.fderiv hz w
  have diff : DifferentiableAt ℝ (fun z => J.first z w) y := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ eq.symm
    exact (ContinuousLinearMap.apply ℝ ℝ w).differentiableAt.comp y
      (((hJ.smooth y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have second : fderiv ℝ (fun z => J.first z w) y v = J.second y w v := by
    exact (diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv y v) (line_zero y v).symm).unique
      (hJ.second y hy w v)
  simp only [Jet.atPoint, hJ.fderiv hy, eq.fderiv_eq, second]

private theorem square_first (y v : Space) :
    radiusSquare.first y v = 2 * inner ℝ y v := by
  simp only [radiusSquare, ScalarJet.sum, ScalarJet.pow, ScalarJet.mul, ScalarJet.constant,
    ScalarJet.coordinate]
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private theorem square_second (y v w : Space) :
    radiusSquare.second y w v = 2 * inner ℝ v w := by
  simp only [radiusSquare, ScalarJet.sum, ScalarJet.pow, ScalarJet.mul, ScalarJet.constant,
    ScalarJet.coordinate]
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

/-- Reciprocal radius jets, shared by the three Cartesian frame columns. -/
def reciprocalAt (y v w : Space) : Jet ℝ :=
  let R := ‖y‖
  let a := inner ℝ y v
  let b := inner ℝ y w
  let c := inner ℝ v w
  ⟨1/R, -a/R^3, -b/R^3, 3*a*b/R^5-c/R^3⟩

private theorem reciprocal_sound (y v w : Space) (hy : y ≠ 0) :
    let J := radiusJet.inv
    (⟨J.value y, J.first y v, J.first y w, J.second y w v⟩ : Jet ℝ) = reciprocalAt y v w := by
  have hn := norm_ne_zero_iff.mpr hy
  simp only [ScalarJet.inv, radiusJet_value, reciprocalAt, one_div, Jet.mk.injEq, true_and]
  simp only [radiusJet, ScalarJet.sqrt, square_first, square_second, radiusSquare_value,
    Real.sqrt_sq (norm_nonneg y)]
  constructor
  · field_simp
  · constructor
    · field_simp
    · field_simp
      ring

def unitAt (y v w : Space) (i : Fin 3) : Jet ℝ :=
  let q := reciprocalAt y v w
  ⟨y i*q.value, v i*q.value+y i*q.firstV, w i*q.value+y i*q.firstW,
    v i*q.firstW+w i*q.firstV+y i*q.mixed⟩

private theorem unitAt_eq (y v w : Space) (hy : y ≠ 0) (i : Fin 3) :
    (⟨(unitJet i).value y, (unitJet i).first y v, (unitJet i).first y w,
      (unitJet i).second y w v⟩ : Jet ℝ) = unitAt y v w i := by
  let J := radiusJet.inv
  have eq := reciprocal_sound y v w hy
  have a := congrArg Jet.value eq
  have b := congrArg Jet.firstV eq
  have c := congrArg Jet.firstW eq
  have d := congrArg Jet.mixed eq
  change J.value y = _ at a
  change J.first y v = _ at b
  change J.first y w = _ at c
  change J.second y w v = _ at d
  change (⟨y i*J.value y, v i*J.value y+y i*J.first y v, w i*J.value y+y i*J.first y w,
    0*J.value y+w i*J.first y v+(v i*J.first y w+y i*J.second y w v)⟩ : Jet ℝ) = _
  rw [a,b,c,d]
  simp only [unitAt, Jet.mk.injEq, true_and, zero_mul, zero_add]
  ring

def frameAt (a : Fin 3 → Jet ℝ) (i j : Fin 3) : Jet ℝ :=
  let p := (a 2).mul (a i)
  let b := (![ (⟨-1,0,0,0⟩ : Jet ℝ).mul (a 1), a 0, ⟨0,0,0,0⟩ ] : Fin 3 → Jet ℝ) i
  ![a i, ⟨p.value - (if i = 2 then 1 else 0), p.firstV, p.firstW, p.mixed⟩, b] j

/-- The four frame numbers are the actual Cartesian mixed derivatives of
the paper's radial, polar and azimuthal frame. -/
theorem frameAt_eq (y v w : Space) (hy : y ≠ 0) (i j : Fin 3) :
    Jet.atPoint (fun z => frame z i j) y v w = frameAt (unitAt y v w) i j := by
  rw [show (fun z => frame z i j) = (component i j).value from funext (fun z => (component_value i j z).symm),
    jetFromScalar (component_sound i j) hy]
  rw [show unitAt y v w = fun i => ⟨(unitJet i).value y, (unitJet i).first y v,
    (unitJet i).first y w, (unitJet i).second y w v⟩ from funext (fun i => (unitAt_eq y v w hy i).symm)]
  fin_cases j
  · rfl
  · by_cases hi : i = 2 <;>
      simp [frameAt, component, ScalarJet.add, ScalarJet.mul, ScalarJet.constant, Jet.mul, hi, sub_eq_add_neg]
  · fin_cases i <;> rfl

end
end AlpogeBuckmaster.Translation.VelocityChart
