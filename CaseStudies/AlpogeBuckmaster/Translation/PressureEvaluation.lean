import Translation.PressureShape

namespace AlpogeBuckmaster.Translation.PressureShape
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (Spline cellIndex heightRatio weightPoly)
open Filter Set
open scoped Topology
noncomputable section

/-- A local pressure formula uses the selected polynomial as long as neither
chart coordinate crosses an interior knot. -/
def AwayFromKnots (P : ShapeParams) (S : Spline) (y : Space) : Prop :=
  chartCoord P y ∉ (S.mesh.tBreaks.drop 1).dropLast ∧
    heightRatio y ∉ (S.mesh.xBreaks.drop 1).dropLast

def FieldAwayFromKnots (P : ShapeParams) (D : PressureFieldData) (y : Space) : Prop :=
  ∀ κ ∈ D.keys, AwayFromKnots P (D.amp κ).amp y

private theorem count_eventually_eq (cuts : List ℝ) {r : ℝ} (h : r ∉ cuts) :
    (fun u => (cuts.filter (fun b => decide (b ≤ u))).length) =ᶠ[𝓝 r]
      fun _ => (cuts.filter (fun b => decide (b ≤ r))).length := by
  induction cuts with
  | nil => rfl
  | cons b bs ih =>
    have neq : r ≠ b := fun e => h (List.mem_cons.mpr (Or.inl e))
    have tail := ih (fun e => h (List.mem_cons_of_mem _ e))
    rcases lt_or_gt_of_ne neq with lo | hi
    · filter_upwards [gt_mem_nhds lo,tail] with u hu ht
      simpa only [List.filter_cons, decide_eq_false hu.not_ge, decide_eq_false lo.not_ge,
        Bool.false_eq_true, ite_false] using ht
    · filter_upwards [lt_mem_nhds hi,tail] with u hu ht
      simpa only [List.filter_cons, decide_eq_true hu.le, decide_eq_true hi.le, ite_true,
        List.length_cons] using congrArg (·+1) ht

private theorem selector_eventually_eq (knots : List ℝ) {r : ℝ}
    (h : r ∉ (knots.drop 1).dropLast) :
    cellIndex knots =ᶠ[𝓝 r] fun _ => cellIndex knots r :=
  count_eventually_eq _ h

private theorem norm_differentiableAt {y : Space} (h : y ≠ 0) :
    DifferentiableAt ℝ (fun z : Space => ‖z‖) y :=
  differentiableAt_id.norm ℝ h

theorem chartCoord_differentiableAt (P : ShapeParams) {y : Space}
    (hL : 0 < P.chartLength) (hy : y ≠ 0) :
    DifferentiableAt ℝ (chartCoord P) y := by
  change DifferentiableAt ℝ (fun z : Space => ‖z‖ / (‖z‖+P.chartLength)) y
  simp only [div_eq_mul_inv]
  exact (norm_differentiableAt hy).mul
    (((norm_differentiableAt hy).add_const P.chartLength).inv
      (add_pos_of_nonneg_of_pos (norm_nonneg y) hL).ne')

theorem heightRatio_differentiableAt {y : Space} (hy : y ≠ 0) :
    DifferentiableAt ℝ heightRatio y := by
  change DifferentiableAt ℝ (fun z : Space => z 2 / ‖z‖) y
  simp only [div_eq_mul_inv]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.mul
    ((norm_differentiableAt hy).inv (norm_ne_zero_iff.mpr hy))


private def plane (y : Space) : ℂ := (y 0 : ℂ) + (y 1 : ℂ) * Complex.I

private theorem plane_differentiableAt (y : Space) : DifferentiableAt ℝ plane y := by
  have coord (i : Fin 3) : DifferentiableAt ℝ (fun z : Space => (z i : ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  exact (coord 0).add ((coord 1).mul_const Complex.I)

private theorem plane_ne_zero {y : Space} (h : y 0 ≠ 0 ∨ y 1 ≠ 0) : plane y ≠ 0 := by
  intro e
  apply h.elim
  · intro h0
    apply h0
    simpa [plane, Complex.add_re, Complex.mul_re] using congrArg Complex.re e
  · intro h1
    apply h1
    simpa [plane, Complex.add_im, Complex.mul_im] using congrArg Complex.im e

private theorem space_ne_zero {y : Space} (h : y 0 ≠ 0 ∨ y 1 ≠ 0) : y ≠ 0 := by
  rintro rfl
  simp at h

private def unitPlane (y : Space) : ℂ := plane y / (‖plane y‖ : ℂ)

private theorem unitPlane_exp (z : Space) (h : plane z ≠ 0) :
    unitPlane z = Complex.exp (↑(pointAngle z) * Complex.I) := by
  have hn : (‖plane z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
  apply (div_eq_iff hn).2
  rw [mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I (plane z)).symm

private def radialTimeCharacter (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y : Space) : ℂ :=
  Complex.exp (↑(2*Real.pi*(labelTime κ.label : ℝ)*σ +
    (κ.phaseIndex : ℝ)*P.radialPhase (‖y‖^2)) * Complex.I)

private theorem phase_factor (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (z : Space)
    (h : plane z ≠ 0) :
    keyPhase P κ σ z =
      unitPlane z ^ labelAzimuth P.azimuthOrder κ.label * radialTimeCharacter P κ σ z := by
  rw [unitPlane_exp z h,← Complex.exp_int_mul,radialTimeCharacter,← Complex.exp_add,keyPhase]
  congr 1
  push_cast
  ring

theorem keyPhase_differentiableAt (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y : Space)
    (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2))
    (hAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    DifferentiableAt ℝ (keyPhase P κ σ) y := by
  have hpl := plane_differentiableAt y
  have hn := plane_ne_zero hAxis
  have norm : DifferentiableAt ℝ (fun z : Space => (‖plane z‖ : ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y (hpl.norm ℂ hn)
  have den : (‖plane y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hn)
  have hu : unitPlane y ≠ 0 := div_ne_zero hn den
  have diffUnit : DifferentiableAt ℝ unitPlane y := by
    change DifferentiableAt ℝ (fun z => plane z / (‖plane z‖ : ℂ)) y
    simp only [div_eq_mul_inv]
    exact hpl.mul (norm.inv den)
  have power : DifferentiableAt ℝ (fun z => unitPlane z ^ labelAzimuth P.azimuthOrder κ.label) y :=
    (((differentiableAt_id : DifferentiableAt ℂ id (unitPlane y)).zpow
      (Or.inl hu)).restrictScalars ℝ).comp y diffUnit
  have radius : DifferentiableAt ℝ (fun z : Space => ‖z‖^2) y := differentiableAt_id.norm_sq ℝ
  have realPhase := ((hphase.comp y radius).const_mul (κ.phaseIndex : ℝ)).const_add
    (2*Real.pi*(labelTime κ.label : ℝ)*σ)
  have time : DifferentiableAt ℝ (radialTimeCharacter P κ σ) y :=
    ((Complex.ofRealCLM.differentiableAt.comp y realPhase).mul_const Complex.I).cexp
  apply (power.mul time).congr_of_eventuallyEq
  have openPlane : {z : ℂ | z ≠ 0} ∈ 𝓝 (plane y) :=
    isClosed_singleton.isOpen_compl.mem_nhds hn
  exact (hpl.continuousAt.tendsto.eventually openPlane).mono (fun z hz => phase_factor P κ σ z hz)

private theorem eval_differentiableAt {F : Fin 2 → Space → ℂ} {y : Space}
    (h : ∀ i, DifferentiableAt ℝ (F i) y) (p : MvPolynomial (Fin 2) ℂ) :
    DifferentiableAt ℝ (fun z => MvPolynomial.eval (fun i => F i z) p) y := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact differentiableAt_const _
  | add p q hp hq => simp only [MvPolynomial.eval_add]; exact hp.add hq
  | mul_X p i hp => simp only [MvPolynomial.eval_mul,MvPolynomial.eval_X]; exact hp.mul (h i)

private def weightAt (P : ShapeParams) (A : PressureKeyAmp) (z : Space) : ℂ :=
  weightPoly A.lowOrder A.highOrder (chartCoord P z) *
    (((1-heightRatio z^2)^A.axisOrder : ℝ) : ℂ)

/-- The smooth expression through a specified pressure polynomial uses the
same phase, chart, and weight as the paper field. -/
def keyOnCell (P : ShapeParams) (κ : FieldKey) (A : PressureKeyAmp) (σ : ℝ)
    (i j : ℕ) (z : Space) : ℂ :=
  keyPhase P κ σ z * (weightAt P A z *
    MvPolynomial.eval ![(chartCoord P z : ℂ),(heightRatio z : ℂ)] (A.amp.piece i j))

theorem keyValue_eventually_eq (P : ShapeParams) (κ : FieldKey) (A : PressureKeyAmp) (σ : ℝ)
    (y : Space) (hL : 0 < P.chartLength) (hy : y ≠ 0) (away : AwayFromKnots P A.amp y) :
    pressureKeyValue P κ A σ =ᶠ[𝓝 y]
      keyOnCell P κ A σ (cellIndex A.amp.mesh.tBreaks (chartCoord P y))
        (cellIndex A.amp.mesh.xBreaks (heightRatio y)) := by
  have t := (selector_eventually_eq A.amp.mesh.tBreaks away.1).comp_tendsto
    (chartCoord_differentiableAt P hL hy).continuousAt.tendsto
  have x := (selector_eventually_eq A.amp.mesh.xBreaks away.2).comp_tendsto
    (heightRatio_differentiableAt hy).continuousAt.tendsto
  filter_upwards [t,x] with z ht hx
  change cellIndex A.amp.mesh.tBreaks (chartCoord P z) = cellIndex A.amp.mesh.tBreaks (chartCoord P y) at ht
  change cellIndex A.amp.mesh.xBreaks (heightRatio z) = cellIndex A.amp.mesh.xBreaks (heightRatio y) at hx
  simp only [pressureKeyValue,keyOnCell,weightAt,Spline.evalHalf,ht,hx]

theorem keyOnCell_differentiableAt (P : ShapeParams) (κ : FieldKey) (A : PressureKeyAmp) (σ : ℝ)
    (i j : ℕ) (y : Space) (hL : 0 < P.chartLength)
    (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    DifferentiableAt ℝ (keyOnCell P κ A σ i j) y := by
  have hy := space_ne_zero offAxis
  have rt := chartCoord_differentiableAt P hL hy
  have xx := heightRatio_differentiableAt hy
  have phase := keyPhase_differentiableAt P κ σ y hphase offAxis
  have radial : DifferentiableAt ℝ (fun z : Space => weightPoly A.lowOrder A.highOrder (chartCoord P z)) y :=
    Complex.ofRealCLM.differentiableAt.comp y ((rt.pow _).mul ((rt.const_sub 1).pow _))
  have axis : DifferentiableAt ℝ (fun z : Space => (((1-heightRatio z^2)^A.axisOrder : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y (((xx.pow 2).const_sub 1).pow _)
  have coords (c : Fin 2) :
      DifferentiableAt ℝ (fun z : Space => ![(chartCoord P z : ℂ),(heightRatio z : ℂ)] c) y := by
    fin_cases c
    · exact Complex.ofRealCLM.differentiableAt.comp y rt
    · exact Complex.ofRealCLM.differentiableAt.comp y xx
  exact phase.mul ((radial.mul axis).mul (eval_differentiableAt coords (A.amp.piece i j)))

theorem pressureKeyValue_differentiableAt (P : ShapeParams) (κ : FieldKey) (A : PressureKeyAmp) (σ : ℝ)
    (y : Space) (hL : 0 < P.chartLength) (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) (away : AwayFromKnots P A.amp y) :
    DifferentiableAt ℝ (pressureKeyValue P κ A σ) y :=
  (keyOnCell_differentiableAt P κ A σ _ _ y hL hphase offAxis).congr_of_eventuallyEq
    (keyValue_eventually_eq P κ A σ y hL (space_ne_zero offAxis) away)

theorem shapePressure_differentiableAt (P : ShapeParams) (D : PressureFieldData) (σ : ℝ)
    (y : Space) (hL : 0 < P.chartLength) (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) (away : FieldAwayFromKnots P D y) :
    DifferentiableAt ℝ (shapePressure P D σ) y :=
  Complex.reCLM.differentiableAt.comp y
    (DifferentiableAt.fun_sum (fun κ hκ => pressureKeyValue_differentiableAt P κ (D.amp κ) σ y hL hphase
      offAxis (away κ hκ)))

theorem pressure_differentiableAt (R : ProfileShapeEntry k) (Pr : PressureShapeEntry k) (q : Fin k → ℝ)
    (σ : ℝ) (y : Space) (hL : 0 < R.params.chartLength)
    (hphase : DifferentiableAt ℝ (R.paramsAt q).radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) (centre : FieldAwayFromKnots (R.paramsAt q) Pr.centre y)
    (tangent : ∀ i, FieldAwayFromKnots (R.paramsAt q) (Pr.tangent i) y) :
    DifferentiableAt ℝ (Pr.pressure R q σ) y := by
  have smooth (D : PressureFieldData) (away : FieldAwayFromKnots (R.paramsAt q) D y) :=
    shapePressure_differentiableAt (R.paramsAt q) D σ y hL hphase offAxis away
  exact (smooth Pr.centre centre).add
    (DifferentiableAt.fun_sum (fun i _ => (smooth (Pr.tangent i) (tangent i)).const_mul (q i)))

end
end AlpogeBuckmaster.Translation.PressureShape
