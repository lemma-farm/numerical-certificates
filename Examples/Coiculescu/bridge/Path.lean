import NonUniqueEuler.Verify.ContourDSL
import NumericalCertificates.DSL

/-! A rational contour path with one coordinate shared by each pair of successive segments. -/

namespace NonUniqueEuler.Verify.Contract.Path

open NumericalCertificates ContourDSL
open scoped NumericalCertificates

structure Layout (n : ℕ) where
  edge : Fin n → Fin 4
  sign : Fin n → SegmentSign

def Layout.kind {n : ℕ} (p : Layout n) (i : ℕ) : SegTy :=
  if h : i < n then (p.sign ⟨i, h⟩).kind else .P

/-- Every change of slit-plane kind, including the cyclic change at the first vertex. -/
def Layout.junctions {n : ℕ} (p : Layout n) : List (Fin n) :=
  (List.finRange n).filter fun i => isJunction n p.kind i.val

/-- Row `i` contains the exact signed numerator and positive denominator of vertex `i`. -/
abbrev Data (n : ℕ) : TensorTy := ⟨.int, [n + 1, 2]⟩

def coord {n : ℕ} (i : Fin (n + 1)) (j : Fin 2) : Coord (Data n).shape :=
  Fin.cases i (Fin.cases j (fun k => k.elim0))

def verticesTensor {n : ℕ} (t : Fin (n + 1) → ℚ) : Tensor (Data n) :=
  fun ij => ![(t (ij 0)).num, ((t (ij 0)).den : ℤ)] (ij 1)

def vertex {n : ℕ} (w : Tensor (Data n)) (i : Fin (n + 1)) : ℚ :=
  mkRat (w (coord i 0)) (w (coord i 1)).toNat

def parameter {n : ℕ} (w : Tensor (Data n)) (i : ℕ) : ℚ :=
  if h : i < n + 1 then vertex w ⟨i, h⟩ else 4

def segment {n : ℕ} (w : Tensor (Data n)) (i : Fin n) : Seg :=
  ⟨vertex w i.castSucc, vertex w i.succ⟩

/-- A junction query reads the start vertex of its indexed segment. -/
def junctionParam {n : ℕ} (w : Tensor (Data n)) (i : Fin n) : ℚ := (segment w i).t0

private abbrev I0 : TensorTy := ⟨.int, []⟩
private abbrev R0 : TensorTy := ⟨.real, []⟩

def vertexPart {Γ : List TensorTy} {n : ℕ} (w : NumericalCertificates.Slot Γ (Data n))
    (i : Fin (n + 1)) (j : Fin 2) : Step Γ I0 :=
  ∑ᵀ over [w[a,b] as x] => δ[a, .integer i.val] * δ[b, .integer j.val] * x

def anchor {n : ℕ} (i : Fin (n + 1)) (expected : ℤ) : Region (Data n) [] :=
  ⟨[[], []], tensorMap [w] =>
    letTensor p : I0 := vertexPart w i 0;
    letTensor q : I0 := vertexPart w i 1;
    letTensor positiveDenominator : R0 := ∑ᵀ over [q] => q.toReal;
    letTensor exactPoint : R0 := ∑ᵀ over [p,q] => (δ[p - .integer expected * q]).toReal;
    yieldTensors [positiveDenominator, exactPoint]⟩

def edgeBounds {n : ℕ} (p : Layout n) (i : Fin n) : Region (Data n) [] :=
  ⟨[[], [], [], [], []], tensorMap [w] =>
    letTensor a : I0 := vertexPart w i.castSucc 0;
    letTensor b : I0 := vertexPart w i.castSucc 1;
    letTensor c : I0 := vertexPart w i.succ 0;
    letTensor d : I0 := vertexPart w i.succ 1;
    letTensor leftDenominator : R0 := ∑ᵀ over [b] => b.toReal;
    letTensor rightDenominator : R0 := ∑ᵀ over [d] => d.toReal;
    letTensor ordered : R0 := ∑ᵀ over [a,b,c,d] => (c * b - a * d).toReal;
    letTensor leftEdge : R0 := ∑ᵀ over [a,b] => (a - .integer (p.edge i).val * b + 1).toReal;
    letTensor rightEdge : R0 := ∑ᵀ over [c,d] =>
      (.integer ((p.edge i).val + 1) * d - c + 1).toReal;
    yieldTensors [leftDenominator, rightDenominator, ordered, leftEdge, rightEdge]⟩

/-- The two anchors and all adjacent pairs use the same vertex tensor. -/
def certificate {n : ℕ} (p : Layout n) : Certificate (Data n) [] where
  premise := ⟨[], tensorMap [_w] => yieldTensors []⟩
  conclusion := ((List.finRange n).map (edgeBounds p)).foldr Region.inter
    ((anchor 0 0).inter (anchor (Fin.last n) 4))

end NonUniqueEuler.Verify.Contract.Path
