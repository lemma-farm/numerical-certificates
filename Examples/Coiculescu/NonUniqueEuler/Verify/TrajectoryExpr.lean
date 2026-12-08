import NumericalCertificates.DSL
import NumericalCertificates.Real

/-! NumericalCertificates expressions for one Evans Taylor link. The preceding
coefficient rows are expression inputs, so each recurrence refers only to the required rows. -/

namespace NonUniqueEuler.Verify.Trajectory

open NumericalCertificates

variable {V : Kind → Type}

private def realNat (n : Nat) : Expr V .real := .toReal (.integer n)
private def complexNat (n : Nat) : Expr V .complex := .toComplex (realNat n)
private def imagUnit : Expr V .complex := .pair 0 1

/-- A left-to-right sum with an explicit initial term, preserving the coefficient order. -/
def coeffSum (term : Nat → Expr V .complex) (acc : Expr V .complex) (start : Nat) :
    Nat → Expr V .complex
  | 0 => acc
  | n + 1 => coeffSum term (acc + term start) (start + 1) n

/-- Denominator coefficients of `λ + iℓ (ω + G e⁻²ˢ)`. -/
def denominatorExpr (ell k : Nat) (lam : Expr V .complex) (G omega em2 : Expr V .real) :
    Expr V .complex :=
  let imaginary := Expr.pair 0 ((omega + G * em2) * realNat ell)
  if k = 0 then imaginary + lam else imaginary

/-- The nonconstant reciprocal row, with the constant term supplied separately. -/
def reciprocalNextExpr (D R : Nat → Expr V .complex) (R0 : Expr V .complex)
    (k : Nat) : Expr V .complex :=
  let term := fun j => D j * R (k - j)
  Expr.neg (R0 * coeffSum term (term 1) 2 (k - 1))

/-- Reciprocal coefficients. The row at index `k + 1` reads only reciprocal indices at most `k`. -/
def reciprocalExpr (D R : Nat → Expr V .complex) : Nat → Expr V .complex
  | 0 => 1 / D 0
  | k + 1 => reciprocalNextExpr D R (R 0) (k + 1)

/-- Potential coefficients of `ℓ² + iℓ f / D`. -/
def potentialExpr (ell k : Nat) (fs : Nat → Expr V .real) (R : Nat → Expr V .complex) :
    Expr V .complex :=
  let term := fun j => R (k - j) * Expr.toComplex (fs j)
  let correction := imagUnit * (coeffSum term (term 0) 1 k * complexNat ell)
  if k = 0 then correction + complexNat (ell * ell) else correction

/-- Taylor coefficient `k + 2` for `ψ'' = Qψ`. The first two coefficients are supplied inputs. -/
def psiExpr (k : Nat) (Q psi : Nat → Expr V .complex) : Expr V .complex :=
  let term := fun j => Q j * psi (k - j)
  coeffSum term (term 0) 1 k / complexNat ((k + 1) * (k + 2))

/-- Endpoint formulas. `span` is evaluated throughout the step for the remainder term. -/
def endpointExpr (N : Nat) (pc span : Nat → Expr V .complex) (hp khp : Nat → Expr V .real) :
    Expr V .complex × Expr V .complex :=
  (coeffSum (fun k => pc k * Expr.toComplex (hp k)) (pc 0) 1 (N - 1) +
     span N * Expr.toComplex (hp N),
   coeffSum (fun k => pc k * Expr.toComplex (khp k)) (pc 1) 2 (N - 1) +
     span (N + 1) * Expr.toComplex (hp N * realNat (N + 1)))

end NonUniqueEuler.Verify.Trajectory
