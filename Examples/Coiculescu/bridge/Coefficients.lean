import NonUniqueEuler.Verify.TrajectoryExpr

/-! Exact interval contracts for individual rows of the Evans Taylor recurrences. -/

namespace NonUniqueEuler.Verify.CoefficientContract

open NumericalCertificates
open scoped NumericalCertificates

abbrev ProbeTy : TensorTy := ⟨.complex, []⟩
abbrev Probes (n : Nat) : List TensorTy := List.replicate n ProbeTy

/-- The two entries at indices `2*i` and `2*i+1` are the complex lower and upper corners.
The output box follows all input boxes. -/
abbrev WitnessTy (n : Nat) : TensorTy := ⟨.complex, [2 * (n + 1)]⟩

/-- A closed complex rectangle specified by its lower and upper corners. -/
structure ClosedBox where
  lo : ℂ
  hi : ℂ

def ClosedBox.Contains (B : ClosedBox) (z : ℂ) : Prop :=
  B.lo.re ≤ z.re ∧ z.re ≤ B.hi.re ∧ B.lo.im ≤ z.im ∧ z.im ≤ B.hi.im

instance : Membership ℂ ClosedBox := ⟨fun B z => B.Contains z⟩

/-- The order on the single axis of a vector tensor. -/
def vectorCoord {n : Nat} (i : Fin n) : Coord [n] := Fin.cases i (fun j => Fin.elim0 j)

/-- Retrieve one rectangle from a row witness. -/
def witnessBox {n : Nat} (p : Tensor (WitnessTy n)) (i : Fin (n + 1)) : ClosedBox :=
  ⟨p (vectorCoord ⟨2 * i.val, by omega⟩), p (vectorCoord ⟨2 * i.val + 1, by omega⟩)⟩

/-- Pack the input and output corners into the one-axis witness tensor. -/
def packBoxes {n : Nat} (boxes : Fin (n + 1) → ClosedBox) : Tensor (WitnessTy n) := fun j =>
  let i : Fin (2 * (n + 1)) := j 0
  let b := boxes ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then b.lo else b.hi

/-- Supply each exact probe as a scalar tensor. -/
def packProbes : {n : Nat} → (Fin n → ℂ) → Tuple Tensor (Probes n)
  | 0, _ => .nil
  | _ + 1, x => .cons (fun _ => x 0) (packProbes (fun i => x i.succ))

abbrev RowExpr (n : Nat) := Expr (Variable [] (Probes n)) .complex
abbrev BoundTy : TensorTy := ⟨.real, [2, 2]⟩
abbrev BoundShapes (n : Nat) : List Shape := List.replicate n [2, 2]

def liftSlots {Γ ts : List TensorTy} {t : TensorTy} :
    Tuple (Slot Γ) ts → Tuple (Slot (t :: Γ)) ts
  | .nil => .nil
  | .cons x xs => .cons (.next x) (liftSlots xs)

/-- Identity reference tuple. -/
def inputSlots : (Γ : List TensorTy) → Tuple (Slot Γ) Γ
  | [] => .nil
  | t :: ts => .cons .here (liftSlots (t := t) (inputSlots ts))

def probeSlot : {n : Nat} → Fin n → Slot (Probes n) ProbeTy
  | 0, i => i.elim0
  | n + 1, i => Fin.cases .here (fun j => .next (probeSlot (n := n) j)) i

/-- An indexed read from the row's exact scalar input list. -/
def probe (n j : Nat) : RowExpr n :=
  if h : j < n then .var (.entry (probeSlot ⟨j, h⟩)) else 0

/-- The zero margin is represented exactly by Lean's total division: `0 / 0 = 0`. -/
def closedMargin {V : Kind → Type} (x : Expr V .real) : Expr V .real :=
  let negativePart := (x.magnitude - x) / 2
  1 - negativePart / negativePart

def boxStep {Γ : List TensorTy} {n : Nat} (p : Slot Γ (WitnessTy n))
    (x : Slot Γ ProbeTy) (i : Nat) : Step Γ BoundTy :=
  .sum (.cons p (.cons x .nil)) <|
    let part := Expr.var (.outputAxis ⟨0, by decide⟩)
    let side := Expr.var (.outputAxis ⟨1, by decide⟩)
    let j := Expr.var (.inputAxis .here ⟨0, Nat.zero_lt_succ 0⟩)
    let a := Expr.var (.entry .here)
    let x := Expr.var (.entry (.next .here))
    let r : Expr _ .real := Expr.toReal (Expr.delta part)
    let one : Expr _ .real := .toReal (.integer 1)
    let two : Expr _ .real := .toReal (.integer 2)
    let d := Expr.add (.mul r (.sub x.re a.re)) (.mul (.sub one r) (.sub x.im a.im))
    let sign := Expr.sub (.mul two (.toReal (.delta side))) one
    let select := Expr.toReal (.delta (.sub j (.add (.integer (2 * i : Nat)) side)))
    Expr.mul select (closedMargin (.mul sign d))

def putOutput {Γ ts : List TensorTy} {t : TensorTy} (ref : Slot Γ t) :
    TensorMap Γ ts → TensorMap Γ (t :: ts)
  | .ret xs => .ret (.cons ref xs)
  | .bind st tail => .bind st (putOutput (.next ref) tail)

def boxRows {n : Nat} : ∀ {Γ : List TensorTy} {m : Nat},
    Slot Γ (WitnessTy n) → Tuple (Slot Γ) (Probes m) → Nat →
      TensorMap Γ ((BoundShapes m).map fun s => ⟨.real, s⟩)
  | _, 0, _, .nil, _ => .ret .nil
  | _, _ + 1, p, .cons x xs, i =>
    .bind (boxStep p x i) (putOutput .here (boxRows (.next p) (liftSlots xs) (i + 1)))

/-- Projected input bounds are the premise. -/
def rowPremise (n : Nat) : Region (WitnessTy n) (Probes n) :=
  ⟨BoundShapes n, boxRows .here (liftSlots (inputSlots (Probes n))) 0⟩

/-- Evaluate one scalar row and check the claimed output box. -/
def rowConclusion (n : Nat) (e : RowExpr n) : Region (WitnessTy n) (Probes n) :=
  ⟨[[2, 2]], .bind (.sum (liftSlots (inputSlots (Probes n))) e)
    (.bind (boxStep (.next .here) .here n) (.ret (.cons .here .nil)))⟩

/-- A row is certified when its output box contains the expression for every probe admitted
by its input boxes. The recurrence expressions and both regions use exact scalar semantics. -/
def rowCertificate (n : Nat) (e : RowExpr n) : Certificate (WitnessTy n) (Probes n) :=
  ⟨rowPremise n, rowConclusion n e⟩

/-- Validity for this particular proposed witness. -/
def ValidAt {P : TensorTy} {T : List TensorTy} (c : Certificate P T) (p : Tensor P) : Prop :=
  ∀ input : Tuple Tensor T, c.premise.Mem p input → c.conclusion.Mem p input

/-- The denominator row receives `[λ, G, ωₖ, exp(-2s)ₖ]` with the last three entries real. -/
def denominatorRow (ell k : Nat) : RowExpr 4 :=
  Trajectory.denominatorExpr ell k (probe 4 0) (probe 4 1).re (probe 4 2).re (probe 4 3).re

/-- The reciprocal row receives `D₀,…,Dₖ,R₀,…,Rₖ₋₁`. -/
def reciprocalRow (k : Nat) : RowExpr (2 * k + 1) :=
  Trajectory.reciprocalExpr (probe (2 * k + 1)) (fun j => probe (2 * k + 1) (k + 1 + j)) k

/-- The potential row receives `f₀,…,fₖ,R₀,…,Rₖ`. -/
def potentialRow (ell k : Nat) : RowExpr (2 * (k + 1)) :=
  let r := probe (2 * (k + 1))
  Trajectory.potentialExpr ell k (fun j => (r j).re) (fun j => r (k + 1 + j))

/-- The solution row at order `k+2` receives `Q₀,…,Qₖ,ψ₀,…,ψₖ`. -/
def solutionRow (k : Nat) : RowExpr (2 * (k + 1)) :=
  let r := probe (2 * (k + 1))
  Trajectory.psiExpr k r (fun j => r (k + 1 + j))

abbrev denominatorCertificate (ell k : Nat) := rowCertificate 4 (denominatorRow ell k)
abbrev reciprocalCertificate (k : Nat) := rowCertificate (2 * k + 1) (reciprocalRow k)
abbrev potentialCertificate (ell k : Nat) := rowCertificate (2 * (k + 1)) (potentialRow ell k)
abbrev solutionCertificate (k : Nat) := rowCertificate (2 * (k + 1)) (solutionRow k)



/-- The successor recurrence reads only the earlier reciprocal terms. -/
theorem reciprocalExpr_succ {V : Kind → Type} (D R : Nat → Expr V .complex) (k : Nat) :
    Trajectory.reciprocalExpr D R (k + 1) =
      let term := fun j => D j * R (k + 1 - j)
      Expr.neg (R 0 * Trajectory.coeffSum term (term 1) 2 k) := rfl

/-- The expected order of the four denominator row arguments. -/
def denominatorArgs {α : Type} (lam G omega em2 : α) : Nat → α
  | 0 => lam
  | 1 => G
  | 2 => omega
  | _ => em2

/-- Place two coefficient sequences in consecutive blocks. -/
def jetArgs {α : Type} (leftSize : Nat) (left right : Nat → α) (j : Nat) : α :=
  if j < leftSize then left j else right (j - leftSize)

/-- Assemble the coefficient inputs and the claimed output into one row witness. -/
def rowWitness (n : Nat) (xs : Nat → ClosedBox) (out : ClosedBox) : Tensor (WitnessTy n) :=
  packBoxes (fun i => if i.val < n then xs i.val else out)

structure PotentialRows where
  den : Nat → ClosedBox
  recip : Nat → ClosedBox
  out : Nat → ClosedBox

/-- The local obligations for a potential jet, in the order D, R, Q. -/
structure PotentialHolds (N ell : Nat) (lam G : ClosedBox) (omega em2 fs : Nat → ClosedBox)
    (rows : PotentialRows) : Prop where
  denominator : ∀ k < N, ValidAt (denominatorCertificate ell k)
    (rowWitness 4 (denominatorArgs lam G (omega k) (em2 k)) (rows.den k))
  reciprocal : ∀ k < N, ValidAt (reciprocalCertificate k)
    (rowWitness (2 * k + 1) (jetArgs (k + 1) rows.den rows.recip) (rows.recip k))
  potential : ∀ k < N, ValidAt (potentialCertificate ell k)
    (rowWitness (2 * (k + 1)) (jetArgs (k + 1) fs rows.recip) (rows.out k))

structure SolutionRows where
  out : Nat → ClosedBox

/-- The initial boxes and the local obligations for a solution jet. -/
structure SolutionHolds (N : Nat) (Q : Nat → ClosedBox) (a da : ClosedBox)
    (rows : SolutionRows) : Prop where
  value : rows.out 0 = a
  slope : rows.out 1 = da
  solution : ∀ k < N, ValidAt (solutionCertificate k)
    (rowWitness (2 * (k + 1)) (jetArgs (k + 1) Q rows.out) (rows.out (k + 2)))

end NonUniqueEuler.Verify.CoefficientContract
