import NumericalCertificates.DSL
import NonUniqueEuler.Verify.Comp.Grid

/-! Endpoint contracts for the Evans equation. Positive test slack expresses
the closed faces of the witness boxes using the strict residual language. -/

namespace NonUniqueEuler.Verify.Ends

open NumericalCertificates
open scoped NumericalCertificates

abbrev R0 : TensorTy := ⟨.real, []⟩
abbrev C0 : TensorTy := ⟨.complex, []⟩
abbrev Params (n : Nat) : TensorTy := ⟨.real, [n]⟩
abbrev LeftTests : List TensorTy := [R0, C0]
abbrev RightTests : List TensorTy := [R0, C0, C0, C0]

variable {V : Kind → Type}

def rational (q : Rat) : Expr V .real :=
  (Expr.integer q.num).toReal / (Expr.integer q.den).toReal

def realNat (n : Nat) : Expr V .real := (Expr.integer n).toReal

def maximum (a b : Expr V .real) : Expr V .real :=
  (a + b + (a - b).magnitude) / 2

def unitDisk (z : Expr V .complex) : Expr V .complex :=
  z / (maximum 1 z.magnitude).toComplex

def expLeft (ℓ : Nat) : Expr V .real :=
  .exp (realNat ℓ * rational (RD.ξa.toRatExact - RD.ξL.toRatExact))

def expRight (ℓ : Nat) : Expr V .real :=
  .exp (realNat ℓ * rational (RD.ξR.toRatExact - RD.ξb.toRatExact))

def expNormalization (ℓ : Nat) : Expr V .real :=
  .exp (-(realNat ℓ) * rational (RD.ξR.toRatExact - RD.ξL.toRatExact))

def leftValue (ℓ : Nat) (slope : Bool) (eps : Expr V .real) (probe : Expr V .complex) :
    Expr V .complex :=
  let e := expLeft ℓ * realNat (if slope then ℓ else 1)
  e.toComplex + (2 * eps * e).toComplex * unitDisk probe

def rightValue (ℓ : Nat) (eps : Expr V .real) (u v probe : Expr V .complex) : Expr V .complex :=
  let l := realNat ℓ
  let e := expRight ℓ
  let w := maximum (l * u.magnitude) v.magnitude
  (expNormalization ℓ).toComplex *
    (e.toComplex * (v + l.toComplex * u) + (4 * eps * w * e).toComplex * unitDisk probe)

def coordinate {Γ : List TensorTy} {n : Nat} (w : Slot Γ (Params n)) (i : Nat) :
    Step Γ R0 :=
  ∑ᵀ over [w[j] as a] => a * (δ[j - Expr.integer i]).toReal

def face {Γ : List TensorTy} {n : Nat} (w : Slot Γ (Params n))
    (slack : Slot Γ R0) (z : Slot Γ C0) (i : Nat) (realAxis upper : Bool) : Step Γ R0 :=
  ∑ᵀ over [w[j] as a, slack, z] =>
    let c := if realAxis then z.re else z.im
    (δ[j - Expr.integer i]).toReal * (slack + if upper then a - c else c - a)

def epsEndExpr (lam : Expr V .complex) : Expr V .real := 3 * Expr.exp (-50) / lam.re

def leftStep {Γ : List TensorTy} (ℓ : Nat) (slope : Bool) (eps : Slot Γ R0)
    (probe : Slot Γ C0) : Step Γ C0 :=
  ∑ᵀ over [eps, probe] => leftValue ℓ slope eps probe

def chartWeight (offset : Nat) (i : Expr V .int) (x : Expr V .real) : Expr V .real :=
  let t := (1 + Expr.sin x) / 2
  (1 - t) * (δ[i - Expr.integer offset]).toReal +
    t * (δ[i - Expr.integer (offset + 1)]).toReal

def chartStep {Γ : List TensorTy} {n : Nat} (w : Slot Γ (Params n))
    (probe : Slot Γ C0) (offset : Nat) : Step Γ C0 :=
  ∑ᵀ over [w[j] as a, probe] =>
    Expr.pair (a * chartWeight offset j probe.re) (a * chartWeight (offset + 2) j probe.im)

def rightStep {Γ : List TensorTy} (ℓ : Nat) (eps : Slot Γ R0)
    (u v probe : Slot Γ C0) : Step Γ C0 :=
  ∑ᵀ over [eps, u, v, probe] => rightValue ℓ eps u v probe

/-- The slack probes the boundary of the closed box. The separate tolerance
certificate validates the tolerance on the complete input spectral box. -/
def positiveSlack {tests : List TensorTy} {n : Nat}
    (slack : Slot (Params n :: tests) R0) : Region (Params n) tests :=
  ⟨[[]], .ret (.cons slack .nil)⟩

/-- The common end-region tolerance followed by the four faces of the box for
the value or derivative at the first interior grid point. -/
def leftCertificate (ℓ : Nat) (slope : Bool) : Certificate (Params 5) LeftTests where
  premise := positiveSlack (.next .here)
  conclusion := ⟨[[], [], [], []], tensorMap [w, slack, probe] =>
    letTensor eps : R0 := coordinate w 0;
    letTensor y : C0 := leftStep ℓ slope eps probe;
    letTensor lr : R0 := face w slack y 1 true false;
    letTensor ur : R0 := face w slack y 2 true true;
    letTensor li : R0 := face w slack y 3 false false;
    letTensor ui : R0 := face w slack y 4 false true;
    yieldTensors [lr, ur, li, ui]⟩

def outputFaces {Γ : List TensorTy} {n : Nat} (w : Slot Γ (Params n))
    (slack : Slot Γ R0) (z : Slot Γ C0) (offset : Nat) : Step Γ (Params 4) :=
  ∑ᵀ (f) over [w[j] as a, slack, z] =>
    let isRe := (δ[f] + δ[f - 1]).toReal
    let isIm := (δ[f - 2] + δ[f - 3]).toReal
    let sign := (δ[f] - δ[f - 1] + δ[f - 2] - δ[f - 3]).toReal
    (δ[j - (f + Expr.integer offset)]).toReal *
      (slack + sign * (isRe * z.re + isIm * z.im - a))

/-- The common tolerance and the boxes for the last interior value, last
interior derivative, and normalized Evans value. -/
def rightCertificate (ℓ : Nat) : Certificate (Params 13) RightTests where
  premise := positiveSlack (.next .here)
  conclusion := ⟨[[4]], tensorMap [w, slack, pu, pv, pe] =>
    letTensor eps : R0 := coordinate w 0;
    letTensor u : C0 := chartStep w pu 1;
    letTensor v : C0 := chartStep w pv 5;
    letTensor y : C0 := rightStep ℓ eps u v pe;
    letTensor residuals : Params 4 := outputFaces w slack y 9;
    yieldTensors [residuals]⟩

end NonUniqueEuler.Verify.Ends
