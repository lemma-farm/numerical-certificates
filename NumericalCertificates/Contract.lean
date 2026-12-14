module

@[expose] public section

namespace NumericalCertificates

inductive Kind | int | real | complex
  deriving DecidableEq, Repr

abbrev Shape := List Nat
structure TensorTy where
  kind : Kind
  shape : Shape
  deriving DecidableEq, Repr

/-- A typed position in an ordered signature. Repeated types have distinct positions. -/
inductive Slot {α : Type} : List α → α → Type where
  | here : Slot (a :: as) a
  | next : Slot as a → Slot (b :: as) a

inductive Tuple {α : Type} (F : α → Type) : List α → Type where
  | nil : Tuple F []
  | cons : F a → Tuple F as → Tuple F (a :: as)

def Tuple.get {F : α → Type} : Tuple F ts → Slot ts a → F a
  | .cons x _, .here => x
  | .cons _ xs, .next i => xs.get i

inductive Variable (outShape : Shape) (inputs : List TensorTy) : Kind → Type where
  | outputAxis : Fin outShape.length → Variable outShape inputs .int
  | inputAxis : Slot inputs t → Fin t.shape.length → Variable outShape inputs .int
  | entry : Slot inputs t → Variable outShape inputs t.kind

/-- A natural-valued exponent is a literal or a computed integer converted with
`Int.toNat`. Keeping this sort separate preserves the three tensor scalar sorts. -/
inductive NatExpr (integerExpr : Type) where
  | literal : Nat → NatExpr integerExpr
  | ofInt : integerExpr → NatExpr integerExpr

/-- Finite first-order scalar syntax. Even the summand is data. -/
inductive Expr (V : Kind → Type) : Kind → Type where
  | var : V k → Expr V k
  | integer : Int → Expr V .int
  | pi : Expr V .real
  | neg : Expr V k → Expr V k
  | add : Expr V k → Expr V k → Expr V k
  | sub : Expr V k → Expr V k → Expr V k
  | mul : Expr V k → Expr V k → Expr V k
  | div : Expr V k → Expr V k → Expr V k
  | mod : Expr V .int → Expr V .int → Expr V .int
  | delta : Expr V .int → Expr V .int
  | powNat : Expr V k → NatExpr (Expr V .int) → Expr V k
  | toReal : Expr V .int → Expr V .real
  | toComplex : Expr V .real → Expr V .complex
  | pair : Expr V .real → Expr V .real → Expr V .complex
  | re : Expr V .complex → Expr V .real
  | im : Expr V .complex → Expr V .real
  | sin : Expr V .real → Expr V .real
  | cos : Expr V .real → Expr V .real
  | exp : Expr V .real → Expr V .real
  | log : Expr V .real → Expr V .real
  | sqrt : Expr V .real → Expr V .real

inductive Step (Γ : List TensorTy) : TensorTy → Type where
  | range (n : Nat) : Step Γ ⟨.int, [n]⟩
  | sum {inputs : List TensorTy} {out : TensorTy}
      (sources : Tuple (Slot Γ) inputs)
      (body : Expr (Variable out.shape inputs) out.kind) : Step Γ out

/-- Each step binds one tensor. A return selects any ordered tuple of live tensors. -/
inductive TensorMap : List TensorTy → List TensorTy → Type where
  | ret : Tuple (Slot Γ) outputs → TensorMap Γ outputs
  | bind : Step Γ t → TensorMap (t :: Γ) outputs → TensorMap Γ outputs

structure Region (P : TensorTy) (T : List TensorTy) where
  shapes : List Shape
  residuals : TensorMap (P :: T) (shapes.map fun s => ⟨.real, s⟩)

structure Certificate (P : TensorTy) (T : List TensorTy) where
  premise : Region P T
  conclusion : Region P T

end NumericalCertificates
