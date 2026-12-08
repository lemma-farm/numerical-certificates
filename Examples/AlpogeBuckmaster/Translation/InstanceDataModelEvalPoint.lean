import Certificate.InstanceDataModelEvalPoint
import Translation.CellMesh
import Translation.ProfileAngle

namespace AlpogeBuckmaster.Translation.InstanceModel
open NumericalCertificates RealNode CellPolynomials Complex Breakdown Breakdown.CertCell
open scoped ComplexConjugate
open private planeSum planeSum_eq unitPlane unitPlane_eq cis cis_eq from Translation.ProfileAngle
noncomputable section

private theorem upper_eq (z : ℝ) : 1-(|z|-z)/(2*|z|) = if 0 ≤ z then 1 else 0 := by
  by_cases hz : 0 ≤ z
  · simp [hz, abs_of_nonneg hz]
  · have hneg := lt_of_not_ge hz
    have top : |z|-z = 2*|z| := by rw [abs_of_neg hneg]; ring
    simp [hz, top, (abs_pos.mpr hneg.ne).ne']

private theorem unit_eq (y : Space) :
    let p : ℂ := ⟨y 0,y 1⟩
    let r := (pointPlane y).1
    (⟨p.re/r+(1-r/r),p.im/r⟩ : ℂ) = Complex.exp ((pointAngle y : ℂ)*I) := by
  intro p r
  have hr : ‖p‖ = r := by simp [r, p, pointPlane, Complex.norm_def, Complex.normSq_apply, pow_two]
  have ha : pointAngle y = p.arg := congrArg Complex.arg (Complex.re_add_im p)
  rw [ha, ← hr]
  by_cases hp : p = 0
  · apply Complex.ext <;> simp [hp]
  · rw [div_self (norm_ne_zero_iff.mpr hp), sub_self, add_zero]
    exact unitPlane_eq hp

/-- Every entry of the prepared query agrees with the paper's coordinates and
the selected box's packed endpoints. -/
theorem prepareEval_eval (s : Layout n) (K : Fin n) (w : Tensor (Data s))
    (walls : Tensor (CellMesh.Data n)) (σ : ℝ) (y : Space) :
    let B := CellMesh.decodeBox walls K
    (prepareEval s K).eval (.cons w (.cons walls (.cons (fun _ => σ) (.cons (fun u => y (u 0)) .nil)))) =
      .cons w (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂)
        (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂)
        (.cons (fun _ => (pointPlane y).1) (.cons (fun _ => |y 2|)
        (.cons (fun _ => if 0 ≤ y 2 then 1 else 0)
        (.cons (fun _ => Complex.exp ((pointAngle y : ℂ)*I)) (.cons (fun _ => σ) .nil))))))))) := by
  intro B
  let p : Tensor (Vec 3) := fun u => y (u 0)
  let wall (j : Fin 4) : Tensor R0 :=
    (CellRows.endpoint (.here : Slot [CellMesh.Data n] _) (CellMesh.wall K j)).eval (.cons walls .nil)
  let r : Tensor R0 := fun _ => ∑ _ : Coord [],
    Real.sqrt ((planeSum p).re^2+(planeSum p).im^2)
  let z : Tensor R0 := fun _ => ∑ i : Coord [3],
    ((if ((i 0).val : ℤ)-2=0 then 1 else 0 : ℤ) : ℝ) * p i
  let az : Tensor R0 := fun _ => ∑ u : Coord [], Real.sqrt ((z u)^2)
  let upper : Tensor R0 := fun _ => ∑ u : Coord [], ∑ v : Coord [], (1-(az v-z u)/(2*az v))
  let unit : Tensor C0 := fun _ => ∑ _ : Coord [], ∑ u : Coord [],
    (⟨(planeSum p).re/(r u)+(1-r u/(r u)),(planeSum p).im/(r u)⟩ : ℂ)
  change Tuple.cons (F := Tensor) (a := Data s) w (.cons (wall 0) (.cons (wall 1) (.cons (wall 2) (.cons (wall 3)
    (.cons r (.cons az (.cons upper (.cons unit (.cons (a := R0) (fun _ => σ) .nil))))))))) = _
  have hwall (j : Fin 4) : wall j = fun _ => CellMesh.readWall walls (CellMesh.wall K j) := by
    funext u
    exact CellRows.endpoint_eval _ _ _ u
  have hz : z = fun _ => y 2 := by
    funext u
    dsimp only [z, p]
    rw [sumVector, Fin.sum_univ_three]
    norm_num [vecCoord]
  have hr : r = fun _ => (pointPlane y).1 := by
    funext u
    simp [r, planeSum_eq, p, vecCoord, pointPlane, Coord]
  have haz : az = fun _ => |y 2| := by
    funext u
    simp [az, hz, Real.sqrt_sq_eq_abs, Coord]
  have hu : upper = fun _ => if 0 ≤ y 2 then 1 else 0 := by
    funext u
    simpa [upper, haz, hz, Coord] using upper_eq (y 2)
  have hunit : unit = fun _ => Complex.exp ((pointAngle y : ℂ)*I) := by
    funext u
    simpa [unit, hr, planeSum_eq, p, vecCoord, Coord] using unit_eq y
  rw [hwall, hwall, hwall, hwall, hr, haz, hu, hunit]
  rfl

private theorem phasePower_eq (m : ℕ) (a : ℤ) (θ : ℝ) :
    let u := Complex.exp ((θ : ℂ)*I)
    (if a < 0 then conj u else u)^(m*a.natAbs) =
      Complex.exp (↑((a : ℝ)*m*θ)*I) := by
  intro u
  cases a with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, not_lt.mpr, ite_false,
      Int.natAbs_natCast, Int.cast_natCast, u]
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  | negSucc n =>
    simp only [Int.negSucc_lt_zero, ite_true, Int.natAbs_negSucc, Int.cast_negSucc, u]
    rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
    push_cast
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    ring

/-- With the prepared unit phase, the finite harmonic power gives the
paper's phase for any azimuthal order and time. -/
theorem phaseValue_eval (m : ℕ) (ι : ℤ × ℤ) (σ θ : ℝ) :
    (phaseValue m ι).eval (.cons (fun _ => Complex.exp ((θ : ℂ)*I)) (.cons (fun _ => σ) .nil)) =
      .cons (fun _ => labelPhase m ι σ θ) .nil := by
  let u := Complex.exp ((θ : ℂ)*I)
  let a := 2*Real.pi*((2*ι.2-ι.1 : ℤ) : ℝ)*σ
  have eq :
      (if ι.1 < 0 then conj u else u)^(m*ι.1.natAbs) * cis a = labelPhase m ι σ θ := by
    rw [phasePower_eq m ι.1 θ, cis_eq, ← Complex.exp_add, ← add_mul]
    unfold labelPhase
    rw [← Complex.ofReal_add]
    have az : (ι.1 : ℝ)*m = (labelAzimuth m ι : ℝ) := by simp [labelAzimuth]
    rw [az, add_comm]
    rfl
  by_cases hn : ι.1 < 0
  · simp only [phaseValue, hn, ite_true]
    change Tuple.cons (F := Tensor) (a := C0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [],
      (⟨u.re,-u.im⟩ : ℂ)^(m*ι.1.natAbs) * cis a) .nil = _
    have hconj : (⟨u.re,-u.im⟩ : ℂ) = conj u := rfl
    simp only [hn, ite_true] at eq
    simp [Coord, hconj, eq]
  · simp only [phaseValue, hn, ite_false]
    change Tuple.cons (F := Tensor) (a := C0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [],
      u^(m*ι.1.natAbs) * cis a) .nil = _
    simp only [hn, ite_false] at eq
    simp [Coord, eq]

end
end AlpogeBuckmaster.Translation.InstanceModel
