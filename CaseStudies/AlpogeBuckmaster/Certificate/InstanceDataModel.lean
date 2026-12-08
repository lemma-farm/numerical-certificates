import Certificate.CellRows

namespace AlpogeBuckmaster.Translation.InstanceModel
open NumericalCertificates RealNode ComplexNode

inductive Field where
  | velocity | vorticity | strain | vorticityGrad
  deriving DecidableEq

def Field.components : Field → ℕ
  | .velocity | .vorticity => 3
  | .strain | .vorticityGrad => 9

/-- One polynomial table for a representative of a pair of opposite labels. -/
structure Block (n : ℕ) where
  cell : Fin n
  field : Field
  label : ℤ × ℤ
  degree : ℕ

def Block.width (b : Block n) := b.field.components * (b.degree+1) * (b.degree+1)

structure Layout (n : ℕ) where
  blocks : List (Block n)

def Block.represents (b : Block n) (K : Fin n) (f : Field) (ι : ℤ × ℤ) : Prop :=
  b.cell = K ∧ b.field = f ∧ (ι = b.label ∨ ι = -b.label)

instance (b : Block n) (K f ι) : Decidable (b.represents K f ι) := by
  unfold Block.represents
  infer_instance

def Layout.valid (s : Layout n) : Prop :=
  s.blocks.Pairwise fun a b => ¬ a.represents b.cell b.field b.label

instance (s : Layout n) : Decidable s.valid := by
  unfold Layout.valid
  infer_instance

/-- One inverse period, then nine real error bounds per cell, then the
complex tables in the order of the representative list. -/
abbrev Data (s : Layout n) := CVec (1+9*n+(s.blocks.map Block.width).sum)

def certificate (s : Layout n) : Certificate (Data s) [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := ⟨[[],[n,9]], tensorMap [w,ε] =>
    letTensor distinct : R0 := ∑ᵀ over [] => Expr.toReal (.integer (if s.valid then 1 else 0));
    letTensor margin : ⟨.real,[n,9]⟩ := ∑ᵀ (i,j) over [w[k] as z,ε] =>
      δ[k,1+9*i+j] * (z.re+ε);
    yieldTensors [distinct,margin]⟩

/-- Compare the same model inverse period to a query's inverse period. -/
def periodCheck (s : Layout n) : TensorMap [Data s,R0,R0] [Vec n] :=
  tensorMap [w,ε,f] =>
    letTensor center : R0 := CellRows.endpoint w 0;
    letTensor margin : Vec n := ∑ᵀ (i) over [w[j] as z,ε,f,center] =>
      δ[j,9+9*i] * (z.re-|f-center|+ε);
    yieldTensors [margin]

end AlpogeBuckmaster.Translation.InstanceModel
