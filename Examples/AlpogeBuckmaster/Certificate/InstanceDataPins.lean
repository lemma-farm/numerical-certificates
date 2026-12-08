import Certificate.PotentialLayout
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

namespace AlpogeBuckmaster.Translation.InstanceDataPins

open NumericalCertificates PotentialEntry

abbrev Layout (P : TensorTy) (k n : ℕ) := Fin k → PinCellLayout P n
abbrev Coefficients (d : ℕ) : TensorTy := ⟨.complex, [d+1, d+1]⟩

def closedLabels (s : PinCellLayout P n) (K : Fin n) : Prop :=
  ∀ l ∈ s.labels K, -l ∈ s.labels K ∧ (-l.1,l.2-l.1) ∈ s.labels K

instance (s : PinCellLayout P n) (K : Fin n) : Decidable (closedLabels s K) := by
  unfold closedLabels
  infer_instance

def labelCheck (s : PinCellLayout P n) (K : Fin n) : Region P [R0] :=
  ⟨[[]], tensorMap [_w, _ε] =>
    letTensor closed : R0 := ∑ᵀ over [] => if closedLabels s K then 1 else 0;
    yieldTensors [closed]⟩

def compared (s : PinCellLayout P n) (K : Fin n) : Finset CellMesh.Key :=
  s.coefficientLabels K ∪ (s.coefficientLabels K).image Neg.neg

def comparedList (s : PinCellLayout P n) (K : Fin n) : List CellMesh.Key :=
  Finset.sort (α := ℤ ×ₗ ℤ) (compared s K) (· ≤ ·)

def degreeAt (s : PinCellLayout P n) (K : Fin n) (l : CellMesh.Key) (a b : Fin 3) : ℕ :=
  if h : l ∈ s.coefficientLabels K then (s.polynomial K ⟨l,h⟩ a b).degree else 0

def pad (d e : ℕ) : TensorMap [Coefficients d] [Coefficients e] :=
  tensorMap [a] =>
    letTensor v : Coefficients e := ∑ᵀ (i,j) over [a[p,q]] =>
      Expr.toComplex (δ[p,i] * δ[q,j]) * a;
    yieldTensors [v]

/-- Comparing through a common degree preserves zero extension for both signed tables. -/
def coefficientView (s : PinCellLayout P n) (K : Fin n) (l : CellMesh.Key)
    (a b : Fin 3) (d : ℕ) : TensorMap [P] [Coefficients d] :=
  if h : l ∈ s.coefficientLabels K then
    let p := s.polynomial K ⟨l,h⟩ a b
    p.data.pipeMaps (pad p.degree d)
  else
    tensorMap [_w] =>
      letTensor v : Coefficients d := ∑ᵀ (i,j) over [] => 0;
      yieldTensors [v]

def conjugateMargins (d : ℕ) :
    TensorMap [Coefficients d, Coefficients d, R0] [⟨.real,[d+1,d+1]⟩] :=
  tensorMap [left, right, ε] =>
    letTensor v : ⟨.real,[d+1,d+1]⟩ :=
      ∑ᵀ (i,j) over [left[i,j] as z, right[i,j] as u, ε] =>
        ε - (z.re-u.re)^2 - (z.im+u.im)^2;
    yieldTensors [v]

def coefficientCheck (s : PinCellLayout P n) (K : Fin n) (l : CellMesh.Key)
    (a b : Fin 3) : Region P [R0] :=
  let d := max (degreeAt s K (-l) a b) (degreeAt s K l a b)
  let input : TensorMap [P, R0] [P] := tensorMap [w, _ε] => yieldTensors [w]
  let left := input.pipeMaps (coefficientView s K (-l) a b d)
  let right := input.pipeMaps (coefficientView s K l a b d)
  let both := (left.pairMaps right).pairMaps (positiveSlack P).residuals
  ⟨[[d+1,d+1]], both.pipeMaps (conjugateMargins d)⟩

def checks (s : Layout P k n) : List (Region P [R0]) :=
  (List.finRange k).flatMap fun i => (List.finRange n).flatMap fun K =>
    labelCheck (s i) K :: ((comparedList (s i) K).flatMap fun l =>
      (List.finRange 3).flatMap fun a => (List.finRange 3).map fun b =>
        coefficientCheck (s i) K l a b)

/-- All pin sign and plane-label conditions are finite tests on the given tables. -/
def certificate (s : Layout P k n) : Certificate P [R0] where
  premise := positiveSlack P
  conclusion := (checks s).foldr Region.inter ⟨[], tensorMap [_w, _ε] => yieldTensors []⟩

end AlpogeBuckmaster.Translation.InstanceDataPins
