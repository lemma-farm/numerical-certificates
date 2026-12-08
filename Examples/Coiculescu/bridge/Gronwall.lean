import bridge.Coefficients
import NumericalCertificates.Real
import Batteries.Tactic.OpenPrivate

/-! A whole-step enclosure contract for the two components of a second-order ODE. -/

namespace NonUniqueEuler.Verify.GronwallContract

open NumericalCertificates CoefficientContract
open scoped NumericalCertificates

private abbrev R0 : TensorTy := ⟨.real, []⟩

/-- The two real probe angles can independently reach either endpoint of each component.
The last input is an arbitrary positive slack for the closed enclosure inequalities. -/
abbrev Tests : List TensorTy := [R0, R0, R0]

/-- Width, coefficient bound, positive weight, initial value and slope norm bounds, then the
coefficient box, the two initial boxes, and the two whole-step boxes. Each box uses the
order lower real, upper real, lower imaginary, upper imaginary. -/
abbrev WitnessTy : TensorTy := ⟨.real, [25]⟩

structure Data where
  width : ℝ
  coefficientBound : ℝ
  weight : ℝ
  initialValueNorm : ℝ
  initialSlopeNorm : ℝ
  coefficient : ClosedBox
  initialValue : ClosedBox
  initialSlope : ClosedBox
  wholeValue : ClosedBox
  wholeSlope : ClosedBox

def Data.tensor (d : Data) : Tensor WitnessTy := fun i =>
  let q := d.coefficient
  let a := d.initialValue
  let b := d.initialSlope
  let u := d.wholeValue
  let v := d.wholeSlope
  ![d.width, d.coefficientBound, d.weight, d.initialValueNorm, d.initialSlopeNorm,
    q.lo.re, q.hi.re, q.lo.im, q.hi.im, a.lo.re, a.hi.re, a.lo.im, a.hi.im,
    b.lo.re, b.hi.re, b.lo.im, b.hi.im, u.lo.re, u.hi.re, u.lo.im, u.hi.im,
    v.lo.re, v.hi.re, v.lo.im, v.hi.im] (i 0)

private def field {Γ : List TensorTy} (d : Slot Γ WitnessTy) (j : Fin 25) : Step Γ R0 :=
  ∑ᵀ over [d[i] as x] => δ[i, Expr.integer j.val] * x

private def interval {V : Kind → Type} (lo hi θ : Expr V .real) : Expr V .real :=
  lo + (hi - lo) * (1 + Expr.sin θ) / 2

private def normMargin {Γ : List TensorTy} (loR hiR loI hiI α β ε bound : Slot Γ R0) :
    Step Γ R0 :=
  ∑ᵀ over [loR, hiR, loI, hiI, α, β, ε, bound] =>
    ε + (bound - Expr.sqrt ((interval loR hiR α) ^ 2 + (interval loI hiI β) ^ 2))

private def radius {Γ : List TensorTy} (slope : Bool) (h q κ a b : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [h, q, κ, a, b] =>
    let A := κ * a
    let M := ((A + b + (A - b).magnitude) / 2) * Expr.exp (κ * h)
    if slope then h * q * M / κ else h * M

private def face {Γ : List TensorTy} (initial output r ε : Slot Γ R0) (upper : Bool) :
    Step Γ R0 :=
  ∑ᵀ over [initial, output, r, ε] =>
    ε + ((if upper then output - initial else initial - output) - r)

private def widthGuard {Γ : List TensorTy} (h ε : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [h, ε] => ε + h

private def coefficientGuard {Γ : List TensorTy} (κ q ε : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [κ, q, ε] => ε + (κ ^ 2 - q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private def conclude : TensorMap (WitnessTy :: Tests) (List.replicate 14 R0) :=
  tensorMap [d, α, β, ε] =>
    letTensor h : R0 := field d 0;
    letTensor q : R0 := field d 1;
    letTensor κ : R0 := field d 2;
    letTensor a : R0 := field d 3;
    letTensor b : R0 := field d 4;
    letTensor dr : R0 := radius false h q κ a b;
    letTensor ds : R0 := radius true h q κ a b;
    letTensor hp : R0 := widthGuard h ε;
    letTensor qp : R0 := coefficientGuard κ q ε;
    letTensor qr₀ : R0 := field d 5;
    letTensor qr₁ : R0 := field d 6;
    letTensor qi₀ : R0 := field d 7;
    letTensor qi₁ : R0 := field d 8;
    letTensor ar₀ : R0 := field d 9;
    letTensor ar₁ : R0 := field d 10;
    letTensor ai₀ : R0 := field d 11;
    letTensor ai₁ : R0 := field d 12;
    letTensor br₀ : R0 := field d 13;
    letTensor br₁ : R0 := field d 14;
    letTensor bi₀ : R0 := field d 15;
    letTensor bi₁ : R0 := field d 16;
    letTensor ur₀ : R0 := field d 17;
    letTensor ur₁ : R0 := field d 18;
    letTensor ui₀ : R0 := field d 19;
    letTensor ui₁ : R0 := field d 20;
    letTensor vr₀ : R0 := field d 21;
    letTensor vr₁ : R0 := field d 22;
    letTensor vi₀ : R0 := field d 23;
    letTensor vi₁ : R0 := field d 24;
    letTensor qnorm : R0 := normMargin qr₀ qr₁ qi₀ qi₁ α β ε q;
    letTensor anorm : R0 := normMargin ar₀ ar₁ ai₀ ai₁ α β ε a;
    letTensor bnorm : R0 := normMargin br₀ br₁ bi₀ bi₁ α β ε b;
    letTensor fur₀ : R0 := face ar₀ ur₀ dr ε false;
    letTensor fur₁ : R0 := face ar₁ ur₁ dr ε true;
    letTensor fui₀ : R0 := face ai₀ ui₀ dr ε false;
    letTensor fui₁ : R0 := face ai₁ ui₁ dr ε true;
    letTensor fvr₀ : R0 := face br₀ vr₀ ds ε false;
    letTensor fvr₁ : R0 := face br₁ vr₁ ds ε true;
    letTensor fvi₀ : R0 := face bi₀ vi₀ ds ε false;
    letTensor fvi₁ : R0 := face bi₁ vi₁ ds ε true;
    yieldTensors [hp, κ, qp, qnorm, anorm, bnorm, fur₀, fur₁, fui₀, fui₁, fvr₀, fvr₁, fvi₀, fvi₁]

/-- The witness certifies the Grönwall hypotheses and that each supplied whole-step box
contains the corresponding starting box expanded by the exact Grönwall radius. -/
def certificate : Certificate WitnessTy Tests where
  premise := ⟨[[]], tensorMap [_d, _α, _β, ε] => yieldTensors [ε]⟩
  conclusion := ⟨List.replicate 14 [], conclude⟩

def Holds (d : Data) : Prop :=
  ∀ x : Tuple Tensor Tests, certificate.premise.Mem d.tensor x →
    certificate.conclusion.Mem d.tensor x

theorem valid_of_holds {d : Data} (h : Holds d) : certificate.Valid := ⟨d.tensor, h⟩

noncomputable section

open private withBound withInputs inputRefs liftRefs withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real

private def scalarCoord : Coord [] := fun a => a.elim0

private theorem uniqueScalarCoord (a b : Coord []) : a = b := by
  funext i
  exact i.elim0

private theorem sumScalar {M : Type} [AddCommMonoid M] (f : Coord [] → M) :
    ∑ i, f i = f scalarCoord := by
  have : Unique (Coord []) := ⟨⟨scalarCoord⟩, fun x => uniqueScalarCoord x _⟩
  exact (Fintype.sum_unique f).trans (congrArg f (uniqueScalarCoord _ _))

private theorem allScalar (f : Coord [] → ℝ) : (∀ i, 0 < f i) ↔ 0 < f scalarCoord :=
  ⟨fun h => h _, fun h i => uniqueScalarCoord scalarCoord i ▸ h⟩

private theorem field_eval {Γ : List TensorTy} (env : Tuple Tensor Γ)
    (d : Slot Γ WitnessTy) (j : Fin 25) (o : Coord []) :
    (field d j).eval env o = env.get d (vectorCoord j) := by
  let e : Fin 25 ≃ Coord [25] :=
    ⟨vectorCoord, (· 0), fun _ => rfl, fun c => by
      funext a
      exact Fin.cases rfl (fun b => Fin.elim0 b) a⟩
  change (∑ i : Coord [25], (↑(if (i 0).val - (j.val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) *
    env.get d i) = _
  rw [← e.sum_comp]
  change (∑ i : Fin 25, (↑(if (i.val : ℤ) - (j.val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) *
    env.get d (vectorCoord i)) = _
  have he (i : Fin 25) : (i.val : ℤ) - (j.val : ℤ) = 0 ↔ i = j := by
    rw [sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]
  simp [he]

/-- The point selected by the two real probe angles in the given closed box. -/
def boxProbe (b : ClosedBox) (α β : ℝ) : ℂ :=
  ⟨b.lo.re + (b.hi.re - b.lo.re) * (1 + Real.sin α) / 2,
    b.lo.im + (b.hi.im - b.lo.im) * (1 + Real.sin β) / 2⟩

/-- The exact Grönwall radius computed by the DSL. -/
def Data.radius (d : Data) (slope : Bool) : ℝ :=
  let A := d.weight * d.initialValueNorm
  let B := d.initialSlopeNorm
  let M := (A + B + Real.sqrt ((A - B) ^ 2)) / 2 * Real.exp (d.weight * d.width)
  if slope then d.width * d.coefficientBound * M / d.weight else d.width * M

private theorem widthGuard_eval {Γ : List TensorTy} (env : Tuple Tensor Γ)
    (h ε : Slot Γ R0) (o : Coord []) :
    (widthGuard h ε).eval env o = env.get ε scalarCoord + env.get h scalarCoord := by
  simp only [widthGuard, withVars, scalarSlot, Step.eval, selectTensors, sumPositions, sumScalar]
  rfl

private theorem coefficientGuard_eval {Γ : List TensorTy} (env : Tuple Tensor Γ)
    (κ q ε : Slot Γ R0) (o : Coord []) :
    (coefficientGuard κ q ε).eval env o =
      env.get ε scalarCoord + ((env.get κ scalarCoord : ℝ) ^ 2 - env.get q scalarCoord) := by
  simp only [coefficientGuard, withVars, scalarSlot, Step.eval, selectTensors, sumPositions, sumScalar]
  rfl

private theorem evalSub {V : Kind → Type} (e : ∀ {k}, V k → Scalar k) (x y : Expr V .real) :
    (x - y).eval e = x.eval e - y.eval e := rfl

private theorem evalDiv {V : Kind → Type} (e : ∀ {k}, V k → Scalar k) (x y : Expr V .real) :
    (x / y).eval e = x.eval e / y.eval e := rfl

private theorem evalPow {V : Kind → Type} (e : ∀ {k}, V k → Scalar k) (x : Expr V .real)
    (n : Nat) : (x ^ n).eval e = x.eval e ^ n := rfl

private theorem normMargin_eval {Γ : List TensorTy} (env : Tuple Tensor Γ)
    (loR hiR loI hiI α β ε bound : Slot Γ R0) (o : Coord []) :
    (normMargin loR hiR loI hiI α β ε bound).eval env o =
      env.get ε scalarCoord + (env.get bound scalarCoord - ‖boxProbe
        ⟨⟨env.get loR scalarCoord, env.get loI scalarCoord⟩,
          ⟨env.get hiR scalarCoord, env.get hiI scalarCoord⟩⟩
        (env.get α scalarCoord) (env.get β scalarCoord)‖) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [normMargin, withVars, scalarSlot, Step.eval, selectTensors, sumPositions, sumScalar]
  simp only [interval, boxProbe, evalSub, evalDiv, evalPow, Expr.eval, lookup, Tuple.get]
  norm_num

private theorem radius_eval {Γ : List TensorTy} (env : Tuple Tensor Γ)
    (slope : Bool) (h q κ a b : Slot Γ R0) (o : Coord []) :
    (radius slope h q κ a b).eval env o =
      let A := env.get κ scalarCoord * env.get a scalarCoord
      let B := env.get b scalarCoord
      let M := (A + B + Real.sqrt ((A - B) ^ 2)) / 2 *
        Real.exp (env.get κ scalarCoord * env.get h scalarCoord)
      if slope then (env.get h scalarCoord : ℝ) * env.get q scalarCoord * M / env.get κ scalarCoord
      else env.get h scalarCoord * M := by
  cases slope <;> simp only [radius, withVars, scalarSlot, Step.eval, selectTensors,
    sumPositions, sumScalar, Bool.false_eq_true, ite_false, ite_true] <;> rfl

private theorem face_eval {Γ : List TensorTy} (env : Tuple Tensor Γ)
    (initial output r ε : Slot Γ R0) (upper : Bool) (o : Coord []) :
    (face initial output r ε upper).eval env o = env.get ε scalarCoord +
      ((if upper then (env.get output scalarCoord : ℝ) - env.get initial scalarCoord
        else env.get initial scalarCoord - env.get output scalarCoord) - env.get r scalarCoord) := by
  cases upper <;> simp only [face, withVars, scalarSlot, Step.eval, selectTensors,
    sumPositions, sumScalar, Bool.false_eq_true, ite_false, ite_true] <;> rfl

/-- All four faces of the larger box enclose the corresponding face after widening. -/
def Faces (initial whole : ClosedBox) (r : ℝ) : Prop :=
  0 ≤ initial.lo.re - whole.lo.re - r ∧ 0 ≤ whole.hi.re - initial.hi.re - r ∧
  0 ≤ initial.lo.im - whole.lo.im - r ∧ 0 ≤ whole.hi.im - initial.hi.im - r

/-- The semantic conditions enforced by the universal Grönwall contract. -/
structure Conditions (d : Data) : Prop where
  width_nonneg : 0 ≤ d.width
  weight_pos : 0 < d.weight
  coefficient_le : 0 ≤ d.weight ^ 2 - d.coefficientBound
  coefficient_norm : ∀ α β : ℝ, ‖boxProbe d.coefficient α β‖ ≤ d.coefficientBound
  initial_value_norm : ∀ α β : ℝ, ‖boxProbe d.initialValue α β‖ ≤ d.initialValueNorm
  initial_slope_norm : ∀ α β : ℝ, ‖boxProbe d.initialSlope α β‖ ≤ d.initialSlopeNorm
  value_faces : Faces d.initialValue d.wholeValue (d.radius false)
  slope_faces : Faces d.initialSlope d.wholeSlope (d.radius true)

private def tests (α β ε : ℝ) : Tuple Tensor Tests :=
  .cons (fun _ => α) (.cons (fun _ => β) (.cons (fun _ => ε) .nil))

private theorem premise_mem (d : Data) (α β ε : ℝ) :
    certificate.premise.Mem d.tensor (tests α β ε) ↔ 0 < ε := by
  change ((∀ _ : Coord [], 0 < ε) ∧ True) ↔ _
  simp [allScalar]

private def Residuals (d : Data) (α β ε : ℝ) : Prop :=
  0 < ε + d.width ∧ 0 < d.weight ∧ 0 < ε + (d.weight ^ 2 - d.coefficientBound) ∧
    0 < ε + (d.coefficientBound - ‖boxProbe d.coefficient α β‖) ∧
    0 < ε + (d.initialValueNorm - ‖boxProbe d.initialValue α β‖) ∧
    0 < ε + (d.initialSlopeNorm - ‖boxProbe d.initialSlope α β‖) ∧
    0 < ε + (d.initialValue.lo.re - d.wholeValue.lo.re - d.radius false) ∧
    0 < ε + (d.wholeValue.hi.re - d.initialValue.hi.re - d.radius false) ∧
    0 < ε + (d.initialValue.lo.im - d.wholeValue.lo.im - d.radius false) ∧
    0 < ε + (d.wholeValue.hi.im - d.initialValue.hi.im - d.radius false) ∧
    0 < ε + (d.initialSlope.lo.re - d.wholeSlope.lo.re - d.radius true) ∧
    0 < ε + (d.wholeSlope.hi.re - d.initialSlope.hi.re - d.radius true) ∧
    0 < ε + (d.initialSlope.lo.im - d.wholeSlope.lo.im - d.radius true) ∧
    0 < ε + (d.wholeSlope.hi.im - d.initialSlope.hi.im - d.radius true)

private theorem evalBind {Γ ts : List TensorTy} {t : TensorTy} (env : Tuple Tensor Γ)
    (st : Step Γ t) (m : TensorMap (t :: Γ) ts) :
    (TensorMap.bind st m).eval env = m.eval (.cons (st.eval env) env) := rfl

private theorem evalRet {Γ ts : List TensorTy} (env : Tuple Tensor Γ)
    (refs : Tuple (Slot Γ) ts) : (TensorMap.ret refs).eval env = selectTensors env refs := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem conclusion_mem (d : Data) (α β ε : ℝ) :
    certificate.conclusion.Mem d.tensor (tests α β ε) ↔ Residuals d α β ε := by
  dsimp only [certificate, Region.Mem, conclude, withInputs, inputRefs, liftRefs, withBound,
    List.replicate_succ, List.replicate_zero]
  simp only [evalBind, evalRet, selectTensors, Tuple.get, allPositive, allScalar,
    widthGuard_eval, coefficientGuard_eval, normMargin_eval, radius_eval, face_eval, field_eval, tests]
  simp [Residuals, Data.radius, Data.tensor, vectorCoord]

private theorem slack_iff (x : ℝ) : (∀ ε > (0 : ℝ), 0 < ε + x) ↔ 0 ≤ x := by
  refine ⟨fun h => ?_, fun h _ hε => add_pos_of_pos_of_nonneg hε h⟩
  by_contra! hneg
  have := h (-x) (by linarith)
  linarith

private theorem unpack (d : Data) :
    Holds d ↔ ∀ α β ε : ℝ, 0 < ε → Residuals d α β ε := by
  constructor
  · intro h α β ε hε
    exact (conclusion_mem _ _ _ _).mp (h _ ((premise_mem _ _ _ _).mpr hε))
  · intro h x hp
    cases x with
    | cons α xs =>
      cases xs with
      | cons β xs =>
        cases xs with
        | cons ε xs =>
          cases xs
          have constant (f : Coord [] → ℝ) : f = fun _ => f scalarCoord :=
            funext fun i => congrArg f (uniqueScalarCoord i scalarCoord)
          rw [constant α, constant β, constant ε] at hp ⊢
          exact (conclusion_mem _ _ _ _).mpr (h _ _ _ ((premise_mem _ _ _ _).mp hp))

/-- An exact semantic description of validity at a fixed Grönwall witness. -/
theorem holds_iff (d : Data) : Holds d ↔ Conditions d := by
  rw [unpack]
  constructor
  · intro h
    have h₀ ε hε := h 0 0 ε hε
    refine ⟨(slack_iff _).1 fun ε hε => (h₀ ε hε).1, (h₀ 1 one_pos).2.1,
      (slack_iff _).1 fun ε hε => (h₀ ε hε).2.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro α β
      exact sub_nonneg.mp ((slack_iff _).1 fun ε hε => (h α β ε hε).2.2.2.1)
    · intro α β
      exact sub_nonneg.mp ((slack_iff _).1 fun ε hε => (h α β ε hε).2.2.2.2.1)
    · intro α β
      exact sub_nonneg.mp ((slack_iff _).1 fun ε hε => (h α β ε hε).2.2.2.2.2.1)
    · exact ⟨(slack_iff _).1 fun ε hε => (h₀ ε hε).2.2.2.2.2.2.1,
        (slack_iff _).1 fun ε hε => (h₀ ε hε).2.2.2.2.2.2.2.1,
        (slack_iff _).1 fun ε hε => (h₀ ε hε).2.2.2.2.2.2.2.2.1,
        (slack_iff _).1 fun ε hε => (h₀ ε hε).2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨(slack_iff _).1 fun ε hε => (h₀ ε hε).2.2.2.2.2.2.2.2.2.2.1,
        (slack_iff _).1 fun ε hε => (h₀ ε hε).2.2.2.2.2.2.2.2.2.2.2.1,
        (slack_iff _).1 fun ε hε => (h₀ ε hε).2.2.2.2.2.2.2.2.2.2.2.2.1,
        (slack_iff _).1 fun ε hε => (h₀ ε hε).2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro h α β ε hε
    obtain ⟨gr₀, gr₁, gi₀, gi₁⟩ := h.value_faces
    obtain ⟨sr₀, sr₁, si₀, si₁⟩ := h.slope_faces
    exact ⟨add_pos_of_pos_of_nonneg hε h.width_nonneg, h.weight_pos,
      add_pos_of_pos_of_nonneg hε h.coefficient_le,
      add_pos_of_pos_of_nonneg hε (sub_nonneg.mpr (h.coefficient_norm α β)),
      add_pos_of_pos_of_nonneg hε (sub_nonneg.mpr (h.initial_value_norm α β)),
      add_pos_of_pos_of_nonneg hε (sub_nonneg.mpr (h.initial_slope_norm α β)),
      add_pos_of_pos_of_nonneg hε gr₀, add_pos_of_pos_of_nonneg hε gr₁,
      add_pos_of_pos_of_nonneg hε gi₀, add_pos_of_pos_of_nonneg hε gi₁,
      add_pos_of_pos_of_nonneg hε sr₀, add_pos_of_pos_of_nonneg hε sr₁,
      add_pos_of_pos_of_nonneg hε si₀, add_pos_of_pos_of_nonneg hε si₁⟩

end
end NonUniqueEuler.Verify.GronwallContract
