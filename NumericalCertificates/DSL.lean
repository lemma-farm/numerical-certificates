import Lean
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import NumericalCertificates.Contract

namespace NumericalCertificates

instance : Coe (Expr V .int) (Expr V .real) := ⟨.toReal⟩
instance : Coe (Expr V .real) (Expr V .complex) := ⟨.toComplex⟩

/-- Integer zero indicator: one at zero, zero elsewhere. -/
def isZero (x : Expr V .int) : Expr V .int := .delta x

instance : Add (Expr V k) := ⟨.add⟩
instance : Sub (Expr V k) := ⟨.sub⟩
instance : Mul (Expr V k) := ⟨.mul⟩
instance : Div (Expr V k) := ⟨.div⟩
instance : Neg (Expr V k) := ⟨.neg⟩
instance : Mod (Expr V .int) := ⟨.mod⟩
instance : HPow (Expr V k) Nat (Expr V k) := ⟨fun x n => .powNat x (.literal n)⟩
instance : HPow (Expr V k) (NatExpr (Expr V .int)) (Expr V k) := ⟨.powNat⟩
instance (n : Nat) : OfNat (Expr V .int) n := ⟨.integer n⟩
instance (n : Nat) : OfNat (Expr V .real) n := ⟨.toReal (.integer n)⟩
instance (n : Nat) : OfNat (Expr V .complex) n :=
  ⟨.toComplex (.toReal (.integer n))⟩

/-- Real magnitude of a scalar expression, expanded using the existing primitives. -/
def Expr.magnitude {V : Kind → Type} : {k : Kind} → Expr V k → Expr V .real
  | .int, x => .sqrt (x.toReal ^ 2)
  | .real, x => .sqrt (x ^ 2)
  | .complex, z => .sqrt (z.re ^ 2 + z.im ^ 2)

/-- Select the meaning of single bars at elaboration time so that native
absolute values still elaborate to Mathlib's `abs` in proofs. -/
scoped syntax:max (name := scalarBars) (priority := high) atomic("|" noWs) term noWs "|" : term

open Lean Meta Elab Term in
@[term_elab scalarBars] private def elabScalarBars : TermElab := fun stx expected => do
  let x : TSyntax `term := ⟨stx[1]⟩
  if let some ty := expected then
    let ty ← whnfR ty
    if ty.isAppOf ``NumericalCertificates.Expr then
      return ← elabTerm (← `(Expr.magnitude $x)) expected
    unless ty.getAppFn.isMVar do
      return ← elabTerm (← `(abs $x)) expected
  let arg ← elabTerm x none
  let ty ← whnfR (← inferType arg)
  tryPostponeIfMVar ty
  mkAppM (if ty.isAppOf ``NumericalCertificates.Expr then ``Expr.magnitude else ``abs) #[arg]

open Lean in
private def slotAt (n : Nat) : MacroM (TSyntax `term) := do
  match n with
  | 0 => `(Slot.here)
  | n + 1 => `(Slot.next $(← slotAt n))

private def liftRefs (newTy : TensorTy) : Tuple (Slot Γ) ts → Tuple (Slot (newTy :: Γ)) ts
  | .nil => .nil
  | .cons r rs => .cons (.next r) (liftRefs newTy rs)

private def inputRefs : (Γ : List TensorTy) → Tuple (Slot Γ) Γ
  | [] => .nil
  | t :: ts => .cons .here (liftRefs t (inputRefs ts))

private def withInputs (f : Tuple (Slot Γ) Γ → TensorMap Γ ts) : TensorMap Γ ts :=
  f (inputRefs Γ)

private def withVars {o : TensorTy} {ts : List TensorTy} (src : Tuple (Slot Γ) ts)
    (f : (Fin o.shape.length → Expr (Variable o.shape ts) .int) →
         (∀ {t}, Slot ts t → Fin t.shape.length → Expr (Variable o.shape ts) .int) →
         (∀ {t}, Slot ts t → Expr (Variable o.shape ts) t.kind) →
         Expr (Variable o.shape ts) o.kind) : Step Γ o :=
  .sum src (f (fun a => .var (.outputAxis a)) (fun i a => .var (.inputAxis i a))
    (fun i => .var (.entry i)))

private def scalarSlot {Γ : List TensorTy} (s : Slot Γ ⟨k, []⟩) := s

declare_syntax_cat tensorSource
syntax ident ("as" ident)? : tensorSource
syntax ident "[" ident,* "]" ("as" ident)? : tensorSource

/-- Embed an integer expression in a specified scalar sort, emitting explicit casts. -/
def Expr.fromInteger {V : Kind → Type} (x : Expr V .int) : (k : Kind) → Expr V k
  | .int => x
  | .real => .toReal x
  | .complex => .toComplex (.toReal x)

/-- Equality indicator of two integer indices, valued in the summand's scalar sort. -/
def indexEq {V : Kind → Type} {k : Kind} (i j : Expr V .int) : Expr V k :=
  (Expr.delta (i - j)).fromInteger k

/-- The unary indicator tests for zero. The binary form compares two indices. -/
scoped macro:max "δ[" x:term "]" : term => `(isZero $x)
scoped macro:max "δ[" i:term "," j:term "]" : term => `(indexEq $i $j)

private def restrictIndex (body : Expr V k) (i j : Expr V .int) : Expr V k :=
  body * δ[i, j]

open Lean in
macro "∑ᵀ" "(" os:ident,* ")" "over" "[" bs:tensorSource,* "]" "=>" body:term : term => do
  let mut coords : Array (TSyntax `ident × TSyntax `term) := #[]
  let mut entries : Array (TSyntax `ident × TSyntax `term) := #[]
  let mut sources : Array (TSyntax `ident × Bool × TSyntax `term) := #[]
  for (i, a) in os.getElems.zipIdx do
    let n := Syntax.mkNumLit (toString a)
    coords := coords.push (i, ← `(outVar ⟨$n, by dsimp <;> decide⟩))
  for (b, h) in bs.getElems.zipIdx do
    let (src, axes, entryName, ref) ← match b with
      | `(tensorSource| $src:ident [$is:ident,*] $[as $entryName:ident]?) =>
        pure (src, is.getElems, entryName, ← `($src))
      | `(tensorSource| $src:ident $[as $entryName:ident]?) =>
        pure (src, #[], entryName, ← `(scalarSlot $src))
      | _ => Macro.throwErrorAt b "expected a tensor source"
    let pos ← slotAt h
    sources := sources.push (src, entryName.isNone, ref)
    entries := entries.push (entryName.getD src, ← `(entryVar $pos))
    for (i, a) in axes.zipIdx do
      let n := Syntax.mkNumLit (toString a)
      coords := coords.push (i, ← `(axisVar $pos ⟨$n, by dsimp <;> decide⟩))
  let mut refs ← `(Tuple.nil)
  for (src, implicitName, ref) in sources.reverse do
    if implicitName && sources.countP (fun s => s.1.getId == src.getId) > 1 then
      Macro.throwErrorAt src "repeated tensor source: give each occurrence a distinct `as` name"
    refs ← `(Tuple.cons $ref $refs)
  let mut e := body
  let mut bindings := #[]
  for (i, x) in coords do
    if bindings.any (fun (p : TSyntax `ident × TSyntax `term) => p.1.getId == i.getId) then
      e ← `(restrictIndex $e $i $x)
    else
      bindings := bindings.push (i,x)
  for (v,x) in entries do
    if bindings.any (fun p => p.1.getId == v.getId) then
      Macro.throwErrorAt v "coefficient names must be distinct from other binders"
    bindings := bindings.push (v,x)
  for (n,x) in bindings.reverse do e ← `(let $n := $x; $e)
  `(withVars $refs (fun outVar axisVar entryVar => $e))

macro "∑ᵀ" "over" "[" bs:tensorSource,* "]" "=>" body:term : term =>
  `(∑ᵀ () over [$bs,*] => $body)

private def withBound (s : Step Γ t) (f : Slot (t :: Γ) t → TensorMap (t :: Γ) ts) :
    TensorMap Γ ts := .bind s (f .here)

declare_syntax_cat tensorBlock
syntax "yieldTensors" "[" ident,* "]" : tensorBlock
syntax "letTensor" ident ":" term ":=" term ";" tensorBlock : tensorBlock

open Lean in
private partial def expandBlock (names : Array (TSyntax `ident)) (b : TSyntax `tensorBlock) :
    MacroM (TSyntax `term) := do
  match b with
  | `(tensorBlock| yieldTensors [$rs:ident,*]) =>
    let mut refs ← `(Tuple.nil)
    for r in rs.getElems.reverse do refs ← `(Tuple.cons $r $refs)
    `(TensorMap.ret $refs)
  | `(tensorBlock| letTensor $n:ident : $t:term := $s:term; $rest:tensorBlock) =>
    if names.any (fun i => i.getId == n.getId) then Macro.throwErrorAt n "duplicate tensor name"
    let mut e ← expandBlock (names.push n) rest
    for i in names.reverse do e ← `(let $i := Slot.next (b := $t) $i; $e)
    `(withBound (t := $t) $s (fun $n => $e))
  | _ => Macro.throwErrorAt b "expected a tensor binding or return"

open Lean in
macro "tensorMap" "[" ns:ident,* "]" "=>" b:tensorBlock : term => do
  let names := ns.getElems
  if (names.map (·.getId)).toList.eraseDups.length != names.size then
    Macro.throwError "duplicate input name"
  let e ← expandBlock names b
  let mut pat ← `(Tuple.nil)
  for n in names.reverse do pat ← `(Tuple.cons $n $pat)
  `(withInputs (fun | $pat => $e))

/-- Declare each tensor slot together with its type, followed by the output types. -/
syntax "tensorMap" "[" (ident " : " term),* "]" " → " "[" term,* "]" " => " tensorBlock : term

macro_rules
  | `(tensorMap [$[$names:ident : $types:term],*] → [$outputs:term,*] => $body:tensorBlock) =>
    `((tensorMap [$names,*] => $body : TensorMap [$types,*] [$outputs,*]))

end NumericalCertificates
