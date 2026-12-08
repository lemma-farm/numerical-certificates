import NumericalCertificates.Real
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

/-! Constructive enumeration and offsets for row-major tensors. -/

namespace NumericalCertificates.Coordinates

private def split {n : Nat} {s : Shape} : Coord (n :: s) ≃ Fin n × Coord s where
  toFun x := (x 0, fun a => x a.succ)
  invFun x := Fin.cases x.1 x.2
  left_inv _ := funext (Fin.cases rfl (fun _ => rfl))
  right_inv _ := rfl

/-- The first coordinate is the most significant digit of the row-major offset. -/
def index : (s : Shape) → Coord s ≃ Fin s.prod
  | [] => {
    toFun := fun _ => ⟨0, by decide⟩
    invFun := fun _ i => i.elim0
    left_inv := fun _ => funext (fun i => i.elim0)
    right_inv := fun i => Fin.ext (by
      change 0 = i.val
      have h : i.val < 1 := i.isLt
      omega) }
  | n :: s => split.trans ((Equiv.prodCongr (Equiv.refl (Fin n)) (index s)).trans finProdFinEquiv)

def offset {s : Shape} (c : Coord s) : Nat := (index s c).val

theorem offset_lt {s : Shape} (c : Coord s) : offset c < s.prod := (index s c).isLt

theorem offset_cons {n : Nat} {s : Shape} (c : Coord (n :: s)) :
    offset c = offset (fun i => c i.succ) + s.prod * (c 0).val := rfl

/-- An expression for the offset needs one multiply and add per axis. -/
def offsetExpr {V : Kind → Type} : {s : Shape} →
    (Fin s.length → Expr V .int) → Expr V .int
  | [], _ => .integer 0
  | _ :: s, axis =>
    .add (offsetExpr (fun i : Fin s.length => axis i.succ))
      (.mul (.integer s.prod) (axis 0))

theorem offsetExpr_eval {V : Kind → Type} {s : Shape} (axis : Fin s.length → Expr V .int)
    (env : ∀ {k}, V k → Scalar k) (c : Coord s)
    (h : ∀ a, (axis a).eval env = ((c a).val : Int)) :
    (offsetExpr axis).eval env = (offset c : Int) := by
  induction s with
  | nil => rfl
  | cons n s ih =>
    change (offsetExpr (fun a : Fin s.length => axis a.succ)).eval env +
      (s.prod : Int) * (axis 0).eval env = _
    rw [ih _ (fun a => c a.succ) (fun a => h a.succ), h 0, offset_cons, Nat.cast_add, Nat.cast_mul]

/-- Enumerate exactly one value for each coordinate, in increasing offset order. -/
def values {α : Type} {s : Shape} (f : Coord s → α) : List α :=
  List.ofFn fun i => f ((index s).symm i)

def coordinates (s : Shape) : List (Coord s) := values id

@[simp] theorem values_length {α : Type} {s : Shape} (f : Coord s → α) :
    (values f).length = s.prod := List.length_ofFn

theorem values_getElem_offset {α : Type} {s : Shape} (f : Coord s → α) (c : Coord s) :
    (values f)[offset c]'(by simpa using offset_lt c) = f c := by
  change (List.ofFn (fun j => f ((index s).symm j)))[offset c]'(by simpa using offset_lt c) = f c
  rw [List.getElem_ofFn]
  exact congrArg f ((index s).symm_apply_apply c)

#guard values (s := []) (fun _ => (7 : Int)) == [7]
#guard values (s := [2, 0, 3]) (fun _ => (7 : Int)) == []
#guard values (s := [2, 3]) (fun i => (10 * (i 0).val + (i 1).val : Nat)) == [0, 1, 2, 10, 11, 12]

end NumericalCertificates.Coordinates
