import Batteries.Tactic.OpenPrivate
import Certificate.TreeRowReasonNormalResidual
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode ComplexNode
open private withInputs inputRefs liftRefs withBound from NumericalCertificates.DSL
noncomputable section

structure NormalResidualTables (width count : Nat) where
  wanted : Tensor (CVec width)
  degZero : Tensor (CVec width)
  degOne : Tensor (CVec width)
  right : Tensor (CVec width)
  left : Tensor (CVec width)
  vel : Tensor (CMat count width)
  coef : Tensor (Vec count)
  level : ℝ
  azi : ℝ
  lo : ℝ
  hi : ℝ
  loTest : ℝ
  hiTest : ℝ

def normalFormulaValue (radial : Bool) (degZero degOne right left combination : ℂ)
    (level azi lo hi loTest hiTest : ℝ) : ℂ :=
  let mode := (azi : ℂ) * Complex.I
  if radial then -((1/level : ℝ) : ℂ) * (degZero + mode * degOne)
      - (hiTest : ℂ) * right + (loTest : ℂ) * left + combination
  else -((hi*hiTest : ℝ) : ℂ) * right + ((lo*loTest : ℝ) : ℂ) * left + combination - mode * degOne

def NormalResidualTables.value (b : NormalResidualTables width count) (radial : Bool) (a : Fin width) : ℂ :=
  normalFormulaValue radial (b.degZero (vecCoord a)) (b.degOne (vecCoord a))
    (b.right (vecCoord a)) (b.left (vecCoord a))
    (∑ i : Fin count, (b.coef (vecCoord i) : ℂ) * b.vel (pairCoord i a)) b.level b.azi b.lo b.hi b.loTest b.hiTest

def NormalResidualTables.args (b : NormalResidualTables width count) (ε : ℝ) :
    Tuple Tensor [CVec width, CVec width, CVec width, CVec width, CVec width, CMat count width, Vec count,
      R0, R0, R0, R0, R0, R0, R0] :=
  .cons b.wanted (.cons b.degZero (.cons b.degOne (.cons b.right (.cons b.left (.cons b.vel (.cons b.coef
    (.cons (fun _ => b.level) (.cons (fun _ => b.azi) (.cons (fun _ => b.lo) (.cons (fun _ => b.hi)
      (.cons (fun _ => b.loTest) (.cons (fun _ => b.hiTest) (.cons (fun _ => ε) .nil)))))))))))))

def NormalResidualChecks (radial : Bool) (b : NormalResidualTables width count) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ o, 0 < ((normalResidual width count radial).eval (b.args ε)).get .here o

private def scalarCoord : Coord [] := fun i => Fin.elim0 i

private theorem sumScalar {M : Type} [AddCommMonoid M] (f : Coord [] → M) : ∑ u, f u = f scalarCoord := by
  have same (u : Coord []) : f u = f scalarCoord := congrArg f (funext fun i => Fin.elim0 i)
  simp_rw [same]
  simp [Coord]

private def gateC (a b : Fin n) : ℂ := (gate a b : ℂ)

private theorem gateC_eq (a b : Fin n) : gateC a b = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [gateC, gate_eq, h]

private theorem normalCombination_eval (env : Tuple Tensor Γ) (vel : Slot Γ (CMat count width))
    (coef : Slot Γ (Vec count)) (a : Fin width) :
    (normalCombination vel coef).eval env (vecCoord a) =
      ∑ i : Fin count, (env.get coef (vecCoord i) : ℂ) * env.get vel (pairCoord i a) := by
  change (∑ u : Coord [count], ∑ v : Coord [count,width],
    (env.get coef u : ℂ) * env.get vel v * gateC (u 0) (v 0) * gateC a (v 1)) = _
  simp_rw [sumVector, sumMatrix]
  change (∑ i : Fin count, ∑ j : Fin count, ∑ h : Fin width,
    (env.get coef (vecCoord i) : ℂ) * env.get vel (pairCoord j h) * gateC i j * gateC a h) = _
  simp [gateC_eq, mul_ite]

private theorem normalFormula_eval (env : Tuple Tensor Γ) (radial : Bool)
    (degZero degOne right left combination : Slot Γ (CVec width))
    (level azi lo hi loTest hiTest : Slot Γ R0) (a : Fin width) :
    (normalFormula radial degZero degOne right left combination level azi lo hi loTest hiTest).eval env (vecCoord a) =
      normalFormulaValue radial (env.get degZero (vecCoord a)) (env.get degOne (vecCoord a))
        (env.get right (vecCoord a)) (env.get left (vecCoord a)) (env.get combination (vecCoord a))
        (env.get level scalarCoord) (env.get azi scalarCoord) (env.get lo scalarCoord) (env.get hi scalarCoord)
        (env.get loTest scalarCoord) (env.get hiTest scalarCoord) := by
  calc
    _ = ∑ u : Coord [width], ∑ v : Coord [width], ∑ w : Coord [width], ∑ z : Coord [width], ∑ q : Coord [width],
        ∑ lm : Coord [], ∑ am : Coord [], ∑ l : Coord [], ∑ h : Coord [], ∑ lt : Coord [], ∑ ht : Coord [],
          normalFormulaValue radial (env.get degZero u) (env.get degOne v) (env.get right w) (env.get left z)
            (env.get combination q) (env.get level lm) (env.get azi am) (env.get lo l) (env.get hi h)
            (env.get loTest lt) (env.get hiTest ht) * gateC a (u 0) * gateC a (v 0) * gateC a (w 0) *
            gateC a (z 0) * gateC a (q 0) := by
              cases radial <;> rfl
    _ = _ := by
      simp_rw [sumScalar, sumVector]
      change (∑ u : Fin width, ∑ v : Fin width, ∑ w : Fin width, ∑ z : Fin width, ∑ q : Fin width,
        normalFormulaValue radial (env.get degZero (vecCoord u)) (env.get degOne (vecCoord v))
          (env.get right (vecCoord w)) (env.get left (vecCoord z)) (env.get combination (vecCoord q))
          (env.get level scalarCoord) (env.get azi scalarCoord) (env.get lo scalarCoord) (env.get hi scalarCoord)
          (env.get loTest scalarCoord) (env.get hiTest scalarCoord) * gateC a u * gateC a v * gateC a w *
          gateC a z * gateC a q) = _
      simp [gateC_eq, mul_ite]

private theorem normalSquaredResidual_eval (env : Tuple Tensor Γ) (wanted computed : Slot Γ (CVec width))
    (ε : Slot Γ R0) (a : Fin width) :
    (normalSquaredResidual wanted computed ε).eval env (vecCoord a) =
      env.get ε scalarCoord - Complex.normSq (env.get wanted (vecCoord a) - env.get computed (vecCoord a)) := by
  change (∑ u : Coord [width], ∑ v : Coord [width], ∑ s : Coord [],
    (env.get ε s - Complex.normSq (env.get wanted u - env.get computed v)) * gate a (u 0) * gate a (v 0)) = _
  simp_rw [sumScalar, sumVector]
  change (∑ u : Fin width, ∑ v : Fin width,
    (env.get ε scalarCoord - Complex.normSq (env.get wanted (vecCoord u) - env.get computed (vecCoord v))) *
      gate a u * gate a v) = _
  simp [gate_eq, mul_ite]

set_option maxHeartbeats 500000 in
theorem normalResidual_eval (b : NormalResidualTables width count) (radial : Bool) (ε : ℝ) (a : Fin width) :
    ((normalResidual width count radial).eval (b.args ε)).get .here (vecCoord a) =
      ε - Complex.normSq (b.wanted (vecCoord a) - b.value radial a) := by
  simp only [normalResidual, withInputs, inputRefs, liftRefs, withBound, TensorMap.eval, selectTensors, Tuple.get,
    normalSquaredResidual_eval, normalFormula_eval, normalCombination_eval,
    NormalResidualTables.args, NormalResidualTables.value]

attribute [local irreducible] normalResidual NormalResidualTables.value

/-- The same row must pass at every positive slack, so its squared discrepancy is zero. -/
theorem normalResidual_eq {radial : Bool} {b : NormalResidualTables width count}
    (h : NormalResidualChecks radial b) (a : Fin width) : b.wanted (vecCoord a) = b.value radial a := by
  by_contra different
  let ε := Complex.normSq (b.wanted (vecCoord a) - b.value radial a)
  have he : 0 < ε := Complex.normSq_pos.mpr (sub_ne_zero.mpr different)
  have pass : 0 < ((normalResidual width count radial).eval (b.args ε)).get .here (vecCoord a) :=
    h ε he (vecCoord a)
  rw [normalResidual_eval] at pass
  simp [ε] at pass

end
end AlpogeBuckmaster.Translation.TreeRowReason
