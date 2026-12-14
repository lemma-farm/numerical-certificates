module

public import NumericalCertificates.Contract
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace NumericalCertificates
noncomputable section

@[reducible] def Scalar : Kind → Type
  | .int => ℤ
  | .real => ℝ
  | .complex => ℂ

section
set_option backward.privateInPublic true

private instance (k : Kind) : AddCommMonoid (Scalar k) := by cases k <;> infer_instance
private instance (k : Kind) : Sub (Scalar k) := by cases k <;> infer_instance
private instance (k : Kind) : Neg (Scalar k) := by cases k <;> infer_instance
private instance (k : Kind) : Mul (Scalar k) := by cases k <;> infer_instance
private instance (k : Kind) : Div (Scalar k) := by cases k <;> infer_instance
private instance (k : Kind) : Pow (Scalar k) Nat := by cases k <;> infer_instance

def Expr.eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) :
    Expr V k → Scalar k
  | .var v => env v
  | .integer n => n
  | .pi => Real.pi
  | .neg x => -x.eval env
  | .add x y => x.eval env + y.eval env
  | .sub x y => x.eval env - y.eval env
  | .mul x y => x.eval env * y.eval env
  | .div x y => x.eval env / y.eval env
  | .mod x y => x.eval env % y.eval env
  | .delta x => if x.eval env = 0 then 1 else 0
  | .powNat x (.literal n) => x.eval env ^ n
  | .powNat x (.ofInt n) => x.eval env ^ (n.eval env).toNat
  | .toReal x => (x.eval env : ℤ)
  | .toComplex x => ((x.eval env : ℝ) : ℂ)
  | .pair x y => ⟨x.eval env, y.eval env⟩
  | .re x => (x.eval env).re
  | .im x => (x.eval env).im
  | .sin x => Real.sin (x.eval env)
  | .cos x => Real.cos (x.eval env)
  | .exp x => Real.exp (x.eval env)
  | .log x => Real.log (x.eval env)
  | .sqrt x => Real.sqrt (x.eval env)

abbrev Coord (s : Shape) := (a : Fin s.length) → Fin (s.get a)
abbrev Tensor (t : TensorTy) := Coord t.shape → Scalar t.kind
abbrev Position (t : TensorTy) := Coord t.shape

def selectTensors (env : Tuple Tensor Γ) :
    Tuple (Slot Γ) ts → Tuple Tensor ts
  | .nil => .nil
  | .cons i tail => .cons (env.get i) (selectTensors env tail)

private def sumPositions {M : Type} [AddCommMonoid M] :
    (ts : List TensorTy) → (Tuple Position ts → M) → M
  | [], f => f .nil
  | t :: ts, f => ∑ i : Coord t.shape, sumPositions ts (fun rest => f (.cons i rest))

private def lookup (o : Coord s) (positions : Tuple Position ts)
    (inputs : Tuple Tensor ts) : Variable s ts k → Scalar k
  | .outputAxis a => ((o a).val : ℤ)
  | .inputAxis i a => (((positions.get i) a).val : ℤ)
  | .entry i => (inputs.get i) (positions.get i)

namespace Helpers
export NumericalCertificates (sumPositions lookup)
end Helpers

def Step.eval (env : Tuple Tensor Γ) : Step Γ t → Tensor t
  | .range _ => fun o => ((o ⟨0, by exact Nat.zero_lt_succ 0⟩).val : ℤ)
  | .sum sources body => fun o =>
    let inputs := selectTensors env sources
    sumPositions _ fun positions => body.eval (lookup o positions inputs)

end

def TensorMap.eval : TensorMap Γ ts → Tuple Tensor Γ → Tuple Tensor ts
  | .ret refs, env => selectTensors env refs
  | .bind step tail, env => tail.eval (.cons (step.eval env) env)

def allPositive : (ss : List Shape) →
    Tuple Tensor (ss.map fun s => ⟨.real, s⟩) → Prop
  | [], _ => True
  | _ :: ss, .cons x xs => (∀ i, 0 < x i) ∧ allPositive ss xs

def Region.Mem (r : Region P T) (p : Tensor P) (x : Tuple Tensor T) : Prop :=
  allPositive r.shapes (r.residuals.eval (.cons p x))

def Certificate.Valid (c : Certificate P T) : Prop :=
  ∃ p : Tensor P, ∀ x : Tuple Tensor T, c.premise.Mem p x → c.conclusion.Mem p x

end
end NumericalCertificates
