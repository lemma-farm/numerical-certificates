import Certificate.PotentialCoordinates
import Translation.ProfileAngle
import Auxiliary.ShiftPoints

namespace AlpogeBuckmaster.Translation.PotentialEvaluation
open NumericalCertificates RealNode Breakdown Breakdown.CertCell MeasureTheory
open ShiftEnclosure (vectorTensor)
open scoped ComplexConjugate
open private planeSum planeSum_eq cis_eq unitPlane unitPlane_eq from Translation.ProfileAngle
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
noncomputable section

private theorem scalar_sum {M : Type*} [AddCommMonoid M] (x : M) : (∑ _ : Coord [], x) = x := by
  simp [Coord]

def realCis (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

theorem realCis_eq (θ : ℝ) : realCis θ = Complex.exp ((θ : ℂ)*Complex.I) := cis_eq θ

def plane (y : Space) : ℂ := ⟨y 0,y 1⟩

theorem pointAngle_eq (y : Space) : pointAngle y = (plane y).arg :=
  congrArg Complex.arg (Complex.re_add_im (plane y))

theorem radius_eq (y : Space) : ‖plane y‖ = (pointPlane y).1 := by
  rw [Complex.norm_def]
  simp [plane, Complex.normSq_apply, pointPlane, sq]

private theorem planeCoords_eval (y : Space) :
    planeCoords.eval (.cons (vectorTensor y) .nil) = .cons (fun _ => plane y)
      (.cons (fun _ => y 2) .nil) := by
  change Tuple.cons (F := Tensor) (a := C0) (fun _ => planeSum (vectorTensor y))
    (.cons (a := R0) (fun _ => ∑ u : Coord [3],
      ((if ((u 0).val : ℤ)-2=0 then 1 else 0 : ℤ) : ℝ) * y (u 0)) .nil) = _
  rw [planeSum_eq]
  congr 1
  congr 1
  funext u
  rw [sumVector, Fin.sum_univ_three]
  norm_num [vecCoord]
  rfl

/-- The normalized Cartesian plane agrees with the paper's angle even at
zero, where the removable direction is set to one. -/
private theorem normalized_eq (p : ℂ) :
    (⟨p.re/‖p‖+1-‖p‖/‖p‖,p.im/‖p‖⟩ : ℂ) = realCis p.arg := by
  by_cases hp : p = 0
  · simp [hp, realCis]
  · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    rw [div_self hn, add_sub_cancel_right, realCis_eq]
    exact unitPlane_eq hp

theorem cylindricalCoords_eval (y : Space) :
    cylindricalCoords.eval (.cons (vectorTensor y) .nil) =
      .cons (fun _ => (pointPlane y).1) (.cons (fun _ => (pointPlane y).2)
        (.cons (fun _ => realCis (pointAngle y)) .nil)) := by
  rw [cylindricalCoords, TensorMap.pipeMaps_eval, planeCoords_eval]
  let p := plane y
  let r : ℝ := ∑ _ : Coord [], Real.sqrt (p.re^2+p.im^2)
  have hr : r = ‖p‖ := by simp [r, Complex.norm_def, Complex.normSq_apply, sq]
  unfold normalizePlane
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => r) (.cons (a := R0) (fun _ => y 2)
    (.cons (a := C0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [],
      (⟨p.re/r+1-r/r,p.im/r⟩ : ℂ)) .nil)) = _
  simp only [scalar_sum, hr, normalized_eq]
  rw [radius_eq, pointAngle_eq]
  rfl

private theorem angular_power (n : ℤ) (θ : ℝ) :
    (if n < 0 then conj (realCis θ) else realCis θ)^n.natAbs =
      Complex.exp (↑((n : ℝ)*θ)*Complex.I) := by
  rw [realCis_eq]
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, not_lt.mpr, ite_false,
      Int.natAbs_natCast, Int.cast_natCast]
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  | negSucc n =>
    simp only [Int.negSucc_lt_zero, ite_true, Int.natAbs_negSucc, Int.cast_negSucc]
    rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
    push_cast
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    ring

theorem character_eval (time angle : ℤ) (σ θ : ℝ) (o : Coord []) :
    ((character time angle).eval (.cons (fun _ => realCis θ) (.cons (fun _ => σ) .nil))).get .here o =
      Complex.exp (↑(2*Real.pi*(time : ℝ)*σ + (angle : ℝ)*θ)*Complex.I) := by
  let u := realCis θ
  have H : (∑ _ : Coord [], ∑ _ : Coord [],
      (if angle < 0 then (⟨u.re,-u.im⟩ : ℂ) else u)^angle.natAbs *
        realCis (2*Real.pi*(time : ℝ)*σ)) =
      Complex.exp (↑(2*Real.pi*(time : ℝ)*σ + (angle : ℝ)*θ)*Complex.I) := by
    simp only [scalar_sum]
    have hconj : (⟨u.re,-u.im⟩ : ℂ) = conj u := rfl
    rw [hconj, angular_power, realCis_eq, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]
  by_cases neg : angle < 0
  · simp only [character, neg, ite_true]
    change (∑ _ : Coord [], ∑ _ : Coord [], (⟨u.re,-u.im⟩ : ℂ)^angle.natAbs *
      realCis (2*Real.pi*(time : ℝ)*σ)) = _
    simpa only [neg, ite_true] using H
  · simp only [character, neg, ite_false]
    change (∑ _ : Coord [], ∑ _ : Coord [], u^angle.natAbs *
      realCis (2*Real.pi*(time : ℝ)*σ)) = _
    simpa only [neg, ite_false] using H


theorem frame_eval (a : Fin 3) (θ : ℝ) (i : Fin 3) :
    ((frame a).eval (.cons (fun _ => realCis θ) .nil)).get .here (vecCoord i) =
      frameUnit θ a i := by
  fin_cases a <;> fin_cases i <;>
    simp only [frame, withInputs, inputRefs, liftRefs, withBound, withVars,
      scalarSlot, TensorMap.eval, Step.eval, sumPositions, selectTensors, Expr.eval, indexEq, Expr.fromInteger,
      lookup, Tuple.get, Fin.val_mk]
  all_goals
    dsimp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HMul.hMul, Mul.mul, Neg.neg, OfNat.ofNat, Expr.eval, lookup]
    norm_num [Expr.eval, lookup, Tuple.get, Coord, vecCoord, frameUnit, realCis, CellCert.CellAnalysis.radialUnit,
      CellCert.CellAnalysis.angularUnit, CellCert.CellAnalysis.axialUnit, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, unitVector, PiLp.single_apply, Fin.cases]

end
end AlpogeBuckmaster.Translation.PotentialEvaluation
