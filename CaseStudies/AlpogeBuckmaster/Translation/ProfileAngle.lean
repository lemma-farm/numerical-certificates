import Certificate.ProfileKey
import NumericalCertificates.Auxiliary
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode Complex
open scoped ComplexConjugate
noncomputable section

private def planeSum (y : Tensor (Vec 3)) : ℂ :=
  ∑ i : Coord [3], (⟨((if ((i 0).val : ℤ)-0=0 then 1 else 0 : ℤ) : ℝ) * y i,
    ((if ((i 0).val : ℤ)-1=0 then 1 else 0 : ℤ) : ℝ) * y i⟩ : ℂ)

private theorem planeSum_eq (y : Tensor (Vec 3)) :
    planeSum y = ⟨y (vecCoord 0),y (vecCoord 1)⟩ := by
  unfold planeSum
  rw [sumVector, Fin.sum_univ_three]
  apply Complex.ext <;> norm_num [vecCoord]

private def unitPlane (p : ℂ) : ℂ := ⟨p.re/‖p‖,p.im/‖p‖⟩

private def cis (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

private theorem cis_eq (θ : ℝ) : cis θ = Complex.exp ((θ : ℂ)*I) := by
  apply Complex.ext <;> simp [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem unitPlane_eq {p : ℂ} (hp : p ≠ 0) :
    unitPlane p = Complex.exp ((p.arg : ℂ)*I) := by
  have hn : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hp
  have eq : unitPlane p * (‖p‖ : ℂ) = p := by
    apply Complex.ext <;> simp [unitPlane, norm_ne_zero_iff.mpr hp]
  apply mul_left_injective₀ hn
  change unitPlane p * _ = _ * _
  rw [eq, mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- The normalized-plane power used in the DSL, including the rotation axis. -/
private def angularPower (a : ℤ) (p : ℂ) : ℂ :=
  (if a < 0 then conj (unitPlane p) else unitPlane p)^(azimuthOrder*a.natAbs)

private theorem angularPower_eq (a : ℤ) (p : ℂ) (h : p ≠ 0 ∨ a=0) :
    angularPower a p = Complex.exp (↑((a : ℝ)*azimuthOrder*p.arg)*I) := by
  rcases h with hp | rfl
  · rw [angularPower, unitPlane_eq hp]
    cases a with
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
  · simp [angularPower]
set_option maxHeartbeats 1400000 in
/-- The actual fourth phase output, including its behavior on the rotation
axis. A zero azimuthal frequency always has spatial character one. -/
private theorem basePhase_character_value (l : Layout) (key : Key) (w : Tensor (Data l))
    (t x : Tensor R0) (y : Tensor (Vec 3)) (r sq : Tensor R0)
    (q : Tensor (Vec l.parameters)) (σ : Tensor R0) (o : Coord []) :
    let p : ℂ := ⟨y (vecCoord 0),y (vecCoord 1)⟩
    let env : Tuple Tensor (Prepared l) := .cons w (.cons t (.cons x (.cons y (.cons r
      (.cons sq (.cons q (.cons σ .nil)))))))
    ((basePhase l key).eval env).get (.next (.next (.next .here))) o =
      angularPower key.azimuth p * cis (2*Real.pi*((2*key.timeLabel-key.azimuth : ℤ) : ℝ)*σ o) := by
  intro p env
  have singleton (a : Coord []) : σ a = σ o := congrArg σ (funext fun j => Fin.elim0 j)
  let h := Real.sqrt ((planeSum y).re^2 + (planeSum y).im^2)
  have mag : h = ‖planeSum y‖ := by rw [Complex.norm_def, Complex.normSq_apply]; ring_nf; rfl
  let u : ℂ := ⟨(planeSum y).re/h,(planeSum y).im/h⟩
  have point : u = unitPlane p := by
    change (⟨(planeSum y).re/h,(planeSum y).im/h⟩ : ℂ) = _
    rw [mag, planeSum_eq]; rfl
  by_cases neg : key.azimuth < 0
  · simp only [basePhase, neg, ite_true]
    change (∑ _ : Coord [], ∑ b : Coord [], (⟨u.re,-u.im⟩ : ℂ)^(azimuthOrder*key.azimuth.natAbs) *
      cis (2*Real.pi*((2*key.timeLabel-key.azimuth : ℤ) : ℝ)*σ b)) = _
    simp only [singleton, point, angularPower, neg, ite_true]
    simp [Coord]; exact Or.inl rfl
  · simp only [basePhase, neg, ite_false]
    change (∑ _ : Coord [], ∑ b : Coord [], u^(azimuthOrder*key.azimuth.natAbs) *
      cis (2*Real.pi*((2*key.timeLabel-key.azimuth : ℤ) : ℝ)*σ b)) = _
    simp only [singleton, point, angularPower, neg, ite_false]
    simp [Coord]

/-- Off the rotation axis the finite normalized-plane power is exactly the
paper's exponential of the time and azimuth angles. On the axis the exponent
zero gives the time character, and each nonzero azimuth has zero DSL factor. -/
theorem basePhase_character (l : Layout) (key : Key) (w : Tensor (Data l))
    (t x : Tensor R0) (y : Tensor (Vec 3)) (r sq : Tensor R0)
    (q : Tensor (Vec l.parameters)) (σ : Tensor R0) (o : Coord []) :
    let p : ℂ := ⟨y (vecCoord 0),y (vecCoord 1)⟩
    let env : Tuple Tensor (Prepared l) := .cons w (.cons t (.cons x (.cons y (.cons r
      (.cons sq (.cons q (.cons σ .nil)))))))
    ((basePhase l key).eval env).get (.next (.next (.next .here))) o =
      if p = 0 ∧ key.azimuth ≠ 0 then 0 else
        Complex.exp (↑(2*Real.pi*((2*key.timeLabel-key.azimuth : ℤ) : ℝ)*σ o +
          (key.azimuth : ℝ)*azimuthOrder*p.arg)*I) := by
  intro p env
  rw [basePhase_character_value]
  by_cases zero : p = 0 ∧ key.azimuth ≠ 0
  · rw [ite_eq_left zero]
    have hpow : azimuthOrder*key.azimuth.natAbs ≠ 0 :=
      Nat.mul_ne_zero (by decide) (by simpa using zero.2)
    change angularPower key.azimuth p * _ = 0
    have atZero : unitPlane 0 = 0 := by apply Complex.ext <;> simp [unitPlane]
    simp [angularPower, zero.1, atZero, hpow]
  · rw [ite_eq_right zero]
    change angularPower key.azimuth p * _ = _
    rw [angularPower_eq _ _ (by tauto), cis_eq, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]

open Breakdown Breakdown.CertCell
open Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (azimVecQ heightRatio weightPoly)

/-- Identify the angular and temporal factor with the paper's label phase at
the actual Cartesian point. The exceptional branch occurs on the rotation axis. -/
theorem basePhase_labelPhase (l : Layout) (k : Key) (w : Tensor (Data l))
    (t x r sq : Tensor R0) (q : Tensor (Vec l.parameters)) (σ : ℝ) (y : Space) (o : Coord []) :
    let env : Tuple Tensor (Prepared l) := .cons w (.cons t (.cons x (.cons (fun j => y (j 0))
      (.cons r (.cons sq (.cons q (.cons (fun _ => σ) .nil)))))))
    ((basePhase l k).eval env).get (.next (.next (.next .here))) o =
      if (y 0 = 0 ∧ y 1 = 0) ∧ k.azimuth ≠ 0 then 0 else
        labelPhase azimuthOrder (k.azimuth,k.timeLabel) σ (pointAngle y) := by
  intro env
  rw [basePhase_character]
  have zero (a b : ℝ) : (⟨a,b⟩ : ℂ) = 0 ↔ a = 0 ∧ b = 0 := Complex.ext_iff
  have angle : pointAngle y = (⟨y 0,y 1⟩ : ℂ).arg :=
    congrArg Complex.arg (Complex.re_add_im (⟨y 0,y 1⟩ : ℂ))
  simp only [vecCoord, Fin.cases_zero, zero, angle, labelPhase, labelTime, labelAzimuth,
    Int.cast_mul, Int.cast_natCast]

/-- At the exceptional points of the numerical angular character, the paper's
whole nonaxisymmetric key vector vanishes. This uses only its two explicit
component weights and the zero azimuthal frame, including at the origin. -/
theorem keyVector_zero_on_axis (P : ShapeParams) (k : FieldKey) (A : KeyAmp) (σ : ℝ) (y : Space)
    (hm : k.label.1 ≠ 0) (low : A.lowOrder ≠ 0) (h0 : y 0 = 0) (h1 : y 1 = 0) :
    keyVector P k A σ y = 0 := by
  have normY : ‖y‖ = |y 2| := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
    simp [h0,h1,Real.sqrt_sq_eq_abs]
  have weight : weightPoly A.lowOrder A.highOrder (chartCoord P y) * axisFactor (heightRatio y) = 0 := by
    by_cases h2 : y 2 = 0
    · simp [chartCoord,normY,h2,weightPoly,low]
    · have hs : heightRatio y ^ 2 = 1 := by
        rw [heightRatio,normY,div_pow,sq_abs,div_self (pow_ne_zero _ h2)]
      simp [axisFactor,hs]
  have az (i : Fin 3) : azimVecQ y i = 0 := by fin_cases i <;> simp [azimVecQ,h0,h1]
  funext i
  simp [keyVector,reducedComps,hm,weight,az]

/-- Replacing the paper's label phase by its DSL factor preserves every
Cartesian key component, including on the rotation axis. The remaining
radial phase and reduced components are those in the authors' definition. -/
theorem labelFactor_keyVector (l : Layout) (k : Key) (w : Tensor (Data l))
    (t x r sq : Tensor R0) (q : Tensor (Vec l.parameters)) (σ : ℝ) (y : Space) (o : Coord [])
    (P : ShapeParams) (order : P.azimuthOrder = azimuthOrder) (A : KeyAmp)
    (low : k.azimuth ≠ 0 → A.lowOrder ≠ 0) (i : Fin 3) :
    let K : FieldKey := ⟨(k.azimuth,k.timeLabel),k.phaseIndex⟩
    let env : Tuple Tensor (Prepared l) := .cons w (.cons t (.cons x (.cons (fun j => y (j 0))
      (.cons r (.cons sq (.cons q (.cons (fun _ => σ) .nil)))))))
    let factor := ((basePhase l k).eval env).get (.next (.next (.next .here))) o
    let v := reducedComps P K A (chartCoord P y) (heightRatio y)
    factor * Complex.exp (↑((k.phaseIndex : ℝ)*P.radialPhase (‖y‖^2))*I) *
      (v 0 * (Breakdown.CellCert.GivenFields.radialVec y i : ℂ) +
        v 1 * (Breakdown.CellCert.GivenFields.polarVecQ y i : ℂ) +
        v 2 * (azimVecQ y i : ℂ)) = keyVector P K A σ y i := by
  intro K env factor v
  dsimp only [factor]
  rw [basePhase_labelPhase]
  by_cases h : (y 0 = 0 ∧ y 1 = 0) ∧ k.azimuth ≠ 0
  · rw [ite_eq_left h,keyVector_zero_on_axis P K A σ y h.2 (low h.2) h.1.1 h.1.2]
    simp
  · rw [ite_eq_right h]
    change _ * _ * _ = keyPhase P K σ y * _
    congr 1
    rw [labelPhase,keyPhase,order,← Complex.exp_add]
    congr 1
    push_cast
    ring

end
end AlpogeBuckmaster.Translation.ProfileKey
