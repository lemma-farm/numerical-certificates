import Certificate.SignedTree
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.TreeCandidate
open NumericalCertificates RealNode
open ComplexNode (CMat CVec)
open SignedTree (Forms)

namespace Packed

inductive NodeShape where
  | real (pos : ℕ)
  | complex (rows pos neg : ℕ)

def NodeShape.fields (width : ℕ) : NodeShape → List ℕ
  | .real pos => [width*width, width*width, width*width, width*width,
      width, width, width, width*pos]
  | .complex n pos neg => [n*n, n*n, n*n, n*n, n, n, n, n*pos, n*neg, n, 1]

def treeFields (rows slaved free nulls nodes cols : ℕ) : List ℕ :=
  let width := slaved + free
  [rows*width, width*width, nulls*width*width, slaved*free,
    nodes*width, width*cols, nodes*width*width]

def fieldOffset (start : ℕ) (fields : List ℕ) (i : ℕ) : ℕ :=
  start + (fields.take i).sum

def nodeOffset (fields : List ℕ) (width : ℕ) (shape : Fin nodes → NodeShape) (i : Fin nodes) : ℕ :=
  fields.sum + (((List.finRange nodes).take i.val).map fun j => ((shape j).fields width).sum).sum

def size (fields : List ℕ) (width : ℕ) (shape : Fin nodes → NodeShape) : ℕ :=
  fields.sum + ((List.finRange nodes).map fun j => ((shape j).fields width).sum).sum

def complexMatrix (offset : ℕ) : TensorMap [CVec total] [CMat rows cols] :=
  tensorMap [w] =>
    letTensor a : CMat rows cols := ∑ᵀ (i,j) over [w[h] as z] =>
      δ[h,.integer offset+i*.integer cols+j]*z;
    yieldTensors [a]

def realMatrix (offset : ℕ) : TensorMap [CVec total] [Mat rows cols] :=
  tensorMap [w] =>
    letTensor a : Mat rows cols := ∑ᵀ (i,j) over [w[h] as z] =>
      δ[h,.integer offset+i*.integer cols+j]*z.re;
    yieldTensors [a]

def realForms (offset : ℕ) : TensorMap [CVec total] [Forms nodes width] :=
  tensorMap [w] =>
    letTensor a : Forms nodes width := ∑ᵀ (i,j,k) over [w[h] as z] =>
      δ[h,.integer offset+(i*.integer width+j)*.integer width+k]*z.re;
    yieldTensors [a]

def realVector (offset : ℕ) : TensorMap [CVec total] [Vec n] :=
  tensorMap [w] =>
    letTensor a : Vec n := ∑ᵀ (i) over [w[h] as z] => δ[h,.integer offset+i]*z.re;
    yieldTensors [a]

def realScalar (offset : ℕ) : TensorMap [CVec total] [R0] :=
  tensorMap [w] =>
    letTensor a : R0 := ∑ᵀ over [w[h] as z] => δ[h,.integer offset]*z.re;
    yieldTensors [a]

private def intSum (n : ℕ) (term : Fin n → Expr V .int) : Expr V .int :=
  (List.finRange n).foldl (fun sum i => sum + term i) 0

/-- Integer slots use the finite candidate's discrete codes as DSL literals. -/
def intVector (codes : Fin n → ℤ) : TensorMap [CVec total] [Flags n] :=
  tensorMap [_w] =>
    letTensor codesAt : Flags n := ∑ᵀ (i) over [] =>
      intSum n (fun a => δ[i,.integer a.val]*.integer (codes a));
    yieldTensors [codesAt]

def intMatrix (codes : Fin n → Fin m → ℤ) : TensorMap [CVec total] [⟨.int,[n,m]⟩] :=
  tensorMap [_w] =>
    letTensor codesAt : ⟨.int,[n,m]⟩ := ∑ᵀ (i,j) over [] =>
      intSum n (fun a => intSum m (fun b => δ[i,.integer a.val]*δ[j,.integer b.val]*.integer (codes a b)));
    yieldTensors [codesAt]

end Packed
end AlpogeBuckmaster.Translation.TreeCandidate
