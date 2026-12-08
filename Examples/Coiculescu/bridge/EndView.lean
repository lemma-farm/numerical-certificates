import bridge.Ends
import bridge.Values
import NumericalCertificates.Auxiliary.Shared

namespace NonUniqueEuler.Verify.Ends

open NumericalCertificates.Auxiliary

open NumericalCertificates NonUniqueEuler.Verify.Contract
open scoped NumericalCertificates

def enoughStep {Γ : List TensorTy} (s eps lower : NumericalCertificates.Slot Γ R0) :
    Step Γ R0 :=
  ∑ᵀ over [s, eps, lower] => s + (eps - epsEndExpr (Expr.toComplex lower))

def capStep {Γ : List TensorTy} (s eps : NumericalCertificates.Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [s, eps] => s + (1 - eps)

/-- Validate tolerance on the full spectral rectangle. Its real lower face is
strictly positive. Positive slack tests the two closed tolerance inequalities. -/
def toleranceCertificate : Certificate (Params 2) [R0] where
  premise := positiveSlack (.next .here)
  conclusion := ⟨[[], [], []], tensorMap [w, s] =>
    letTensor lower : R0 := coordinate w 0;
    letTensor eps : R0 := coordinate w 1;
    letTensor enough : R0 := enoughStep s eps lower;
    letTensor cap : R0 := capStep s eps;
    yieldTensors [lower, enough, cap]⟩

def toleranceFields {l : Layout} (q : Fin l.queries) (i : Coord [2]) : Field l :=
  ![Field.lambda q 0, Field.tolerance q] (i 0)

def leftFields {l : Layout} (q : Fin l.queries) (slope : Bool) (i : Coord [5]) : Field l :=
  Fin.cases (Field.tolerance q)
    (fun f => Field.initial q (if slope then slopeFace f else valueFace f)) (i 0)

def rightFields {l : Layout} (q : Fin l.queries) (i : Coord [13]) : Field l :=
  Fin.cases (Field.tolerance q) (fun j : Fin 12 =>
    if h : j.val < 8 then Field.terminal q ⟨j.val, h⟩
    else Field.finalEvans q ⟨j.val - 8, by omega⟩) (i 0)

noncomputable def toleranceObligation {l : Layout} (q : Fin l.queries) : Obligation (Master l) :=
  ⟨Params 2, [R0], toleranceCertificate, projectReal (fun i => .field (toleranceFields q i))⟩

noncomputable def leftObligation {l : Layout} (q : Fin l.queries) (slope : Bool) :
    Obligation (Master l) :=
  ⟨Params 5, LeftTests, leftCertificate 3 slope, projectReal (fun i => .field (leftFields q slope i))⟩

noncomputable def rightObligation {l : Layout} (q : Fin l.queries) : Obligation (Master l) :=
  ⟨Params 13, RightTests, rightCertificate 3, projectReal (fun i => .field (rightFields q i))⟩

/-- The same tolerance, initial faces and final faces are read from the master tensor. -/
noncomputable def obligations {l : Layout} (q : Fin l.queries) : List (Obligation (Master l)) :=
  [toleranceObligation q, leftObligation q false, leftObligation q true, rightObligation q]

end NonUniqueEuler.Verify.Ends
