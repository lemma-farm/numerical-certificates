import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import NumericalCertificates.Real

namespace NumericalCertificates

open private sumPositions lookup from NumericalCertificates.Real
open MeasureTheory
open scoped BigOperators

noncomputable section

instance (k : Kind) : MeasurableSpace (Scalar k) := by
  cases k <;> infer_instance

/-- Each scalar expression preserves measurability, including computed integer
exponents and tests on the discrete integer sort. -/
theorem Expr.measurable_eval {X : Type*} [MeasurableSpace X] {V : Kind → Type}
    (env : X → ∀ {k}, V k → Scalar k)
    (henv : ∀ {k} (v : V k), Measurable fun x => env x v) :
    ∀ {k} (e : Expr V k), Measurable fun x => e.eval (env x)
  | _, .var v => henv v
  | _, .integer _ => measurable_const
  | _, .pi => measurable_const
  | k, .neg a => by
    have ha := Expr.measurable_eval env henv a
    cases k <;> exact ha.neg
  | k, .add a b => by
    have ha := Expr.measurable_eval env henv a
    have hb := Expr.measurable_eval env henv b
    cases k <;> exact ha.add hb
  | k, .sub a b => by
    have ha := Expr.measurable_eval env henv a
    have hb := Expr.measurable_eval env henv b
    cases k <;> exact ha.sub hb
  | k, .mul a b => by
    have ha := Expr.measurable_eval env henv a
    have hb := Expr.measurable_eval env henv b
    cases k <;> exact ha.mul hb
  | k, .div a b => by
    have ha := Expr.measurable_eval env henv a
    have hb := Expr.measurable_eval env henv b
    cases k with
    | int => exact (measurable_of_countable (fun p : ℤ × ℤ => p.1 / p.2)).comp (ha.prodMk hb)
    | real => exact ha.div hb
    | complex => exact ha.div hb
  | _, .mod a b =>
    (measurable_of_countable (fun p : ℤ × ℤ => p.1 % p.2)).comp
      ((Expr.measurable_eval env henv a).prodMk (Expr.measurable_eval env henv b))
  | _, .delta a =>
    (measurable_of_countable (fun i : ℤ => if i = 0 then (1 : ℤ) else 0)).comp
      (Expr.measurable_eval env henv a)
  | k, .powNat a (.literal n) => by
    have ha := Expr.measurable_eval env henv a
    cases k <;> exact ha.pow_const n
  | k, .powNat a (.ofInt n) => by
    have ha := Expr.measurable_eval env henv a
    have hn := (measurable_of_countable Int.toNat).comp (Expr.measurable_eval env henv n)
    cases k <;> exact ha.pow hn
  | _, .toReal a =>
    (measurable_of_countable (fun i : ℤ => (i : ℝ))).comp (Expr.measurable_eval env henv a)
  | _, .toComplex a => Complex.measurable_ofReal.comp (Expr.measurable_eval env henv a)
  | _, .pair a b =>
    Complex.equivRealProdCLM.symm.continuous.measurable.comp
      ((Expr.measurable_eval env henv a).prodMk (Expr.measurable_eval env henv b))
  | _, .re a => Complex.continuous_re.measurable.comp (Expr.measurable_eval env henv a)
  | _, .im a => Complex.continuous_im.measurable.comp (Expr.measurable_eval env henv a)
  | _, .sin a => (Expr.measurable_eval env henv a).sin
  | _, .cos a => (Expr.measurable_eval env henv a).cos
  | _, .exp a => (Expr.measurable_eval env henv a).exp
  | _, .log a => (Expr.measurable_eval env henv a).log
  | _, .sqrt a => (Expr.measurable_eval env henv a).sqrt

private theorem measurable_sumPositions {X : Type*} {M : Type} [MeasurableSpace X]
    [MeasurableSpace M] [AddCommMonoid M] [MeasurableAdd₂ M] :
    ∀ (ts : List TensorTy) (f : Tuple Position ts → X → M),
      (∀ p, Measurable (f p)) → Measurable fun x => sumPositions ts (fun p => f p x)
  | [], _, hf => hf .nil
  | _ :: ts, f, hf => Finset.measurable_fun_sum _ fun i _ =>
    measurable_sumPositions ts (fun ps => f (.cons i ps)) (fun ps => hf (.cons i ps))

private theorem measurable_select {X : Type*} [MeasurableSpace X] {Γ ts : List TensorTy}
    (refs : Tuple (Slot Γ) ts) (env : X → Tuple Tensor Γ)
    (henv : ∀ {t} (i : Slot Γ t) (p : Coord t.shape), Measurable fun x => (env x).get i p) :
    ∀ {t} (i : Slot ts t) (p : Coord t.shape), Measurable fun x =>
      (selectTensors (env x) refs).get i p := by
  induction refs with
  | nil => intro t i; nomatch i
  | cons a rs ih =>
    intro t i p
    cases i with
    | here => exact henv a p
    | next i => exact ih i p

private theorem Step.measurable_eval_at {X : Type*} [MeasurableSpace X] {Γ : List TensorTy}
    {t : TensorTy} (step : Step Γ t) (env : X → Tuple Tensor Γ)
    (henv : ∀ {u} (i : Slot Γ u) (p : Coord u.shape), Measurable fun x => (env x).get i p)
    (out : Coord t.shape) : Measurable fun x => step.eval (env x) out := by
  cases step with
  | range n => exact measurable_const
  | @sum ins t refs e =>
    have evalAt (ps : Tuple Position ins) :
        Measurable fun x => e.eval (lookup out ps (selectTensors (env x) refs)) :=
      Expr.measurable_eval _ (by
        intro u v
        cases v with
        | outputAxis _ => exact measurable_const
        | inputAxis _ _ => exact measurable_const
        | entry i => exact measurable_select refs env henv i (ps.get i)) e
    cases t with
    | mk k dims =>
      cases k <;> exact measurable_sumPositions _ _ evalAt

/-- A finite tensor program has measurable output at each coordinate when each
of its input coordinates is measurable. -/
theorem TensorMap.measurable_eval_at {X : Type*} [MeasurableSpace X] {Γ ts : List TensorTy}
    (program : TensorMap Γ ts) (env : X → Tuple Tensor Γ)
    (henv : ∀ {t} (i : Slot Γ t) (p : Coord t.shape), Measurable fun x => (env x).get i p)
    {t : TensorTy} (i : Slot ts t) (p : Coord t.shape) :
    Measurable fun x => (program.eval (env x)).get i p := by
  induction program with
  | ret refs => exact measurable_select refs env henv i p
  | bind step tail ih =>
    apply ih (fun x => .cons (step.eval (env x)) (env x))
    intro u j o
    cases j with
    | here => exact step.measurable_eval_at env henv o
    | next j => exact henv j o

end
end NumericalCertificates
