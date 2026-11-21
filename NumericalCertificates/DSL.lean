import Lean
import NumericalCertificates.Contract

namespace NumericalCertificates

instance : Add (Expr V k) := ⟨.add⟩
instance : Sub (Expr V k) := ⟨.sub⟩
instance : Mul (Expr V k) := ⟨.mul⟩
instance : Div (Expr V k) := ⟨.div⟩
instance : Neg (Expr V k) := ⟨.neg⟩
instance : Mod (Expr V .int) := ⟨.mod⟩
instance : HPow (Expr V k) Nat (Expr V k) := ⟨.powNat⟩
instance (n : Nat) : OfNat (Expr V .int) n := ⟨.integer n⟩
instance (n : Nat) : OfNat (Expr V .real) n := ⟨.toReal (.integer n)⟩
instance (n : Nat) : OfNat (Expr V .complex) n :=
  ⟨.pair (.toReal (.integer n)) (.toReal (.integer 0))⟩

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

declare_syntax_cat tensorSource
syntax ident "[" ident,* "]" "as" ident : tensorSource

open Lean in
macro "∑ᵀ" "(" os:ident,* ")" "over" "[" bs:tensorSource,* "]" "=>" body:term : term => do
  let mut e := body
  let mut binders := os.getElems
  for b in bs.getElems do
    let `(tensorSource| $_:ident [$is:ident,*] as $v:ident) := b
      | Macro.throwErrorAt b "expected a tensor source"
    binders := (binders ++ is.getElems).push v
  if (binders.map (·.getId)).toList.eraseDups.length != binders.size then
    Macro.throwError "duplicate scalar binder in tensor sum"
  let mut refs ← `(Tuple.nil)
  for (b, h) in bs.getElems.zipIdx.reverse do
    let `(tensorSource| $src:ident [$is:ident,*] as $v:ident) := b
      | Macro.throwErrorAt b "expected a tensor source"
    refs ← `(Tuple.cons $src $refs)
    let pos ← slotAt h
    e ← `(let $v := entryVar $pos; $e)
    for (i, a) in is.getElems.zipIdx.reverse do
      let n := Syntax.mkNumLit (toString a)
      e ← `(let $i := axisVar $pos ⟨$n, by dsimp <;> decide⟩; $e)
  for (i, a) in os.getElems.zipIdx.reverse do
    let n := Syntax.mkNumLit (toString a)
    e ← `(let $i := outVar ⟨$n, by dsimp <;> decide⟩; $e)
  `(withVars $refs (fun outVar axisVar entryVar => $e))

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

end NumericalCertificates
