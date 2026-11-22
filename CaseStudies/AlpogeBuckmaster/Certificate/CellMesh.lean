import Certificate.CellRows
import Mathlib.Data.Finset.Prod

namespace AlpogeBuckmaster.Translation.CellMesh
open NumericalCertificates ComplexNode

abbrev Key := ℤ × ℤ

/-- Degrees are specified only for the finitely many resolved labels. -/
structure Cell where
  axis : Bool
  resolved : Finset Key
  tested : Finset Key
  band : Finset Key
  degrees : {i // i ∈ resolved} → ℤ × ℕ

def Cell.degree (c : Cell) (i : Key) : ℤ × ℕ :=
  if h : i ∈ c.resolved then c.degrees ⟨i,h⟩ else (-1,0)

def Cell.labelsValid (c : Cell) : Prop :=
  c.tested ⊆ c.resolved ∧ Disjoint c.resolved c.band ∧
  (∀ i ∈ c.resolved, -i ∈ c.resolved) ∧ (∀ i ∈ c.tested, -i ∈ c.tested) ∧
  (∀ i ∈ c.band, -i ∈ c.band) ∧ (∀ i ∈ c.resolved, c.axis = true → i.1 = 0) ∧
  (∀ i ∈ c.resolved, -1 ≤ (c.degree i).1) ∧ (∀ i ∈ c.tested, 2 ≤ (c.degree i).1) ∧
  (∀ i ∈ c.resolved, max (c.degree i).1 0 + 2 ≤ ((c.degree i).2 : ℤ)) ∧
  (∀ i ∈ c.resolved, c.degree (-i) = c.degree i)

instance (c : Cell) : Decidable c.labelsValid := by unfold Cell.labelsValid; infer_instance

/-- A discrete certificate of which coordinate separates two interiors.
Touching edges and corners use a weak endpoint inequality. -/
inductive Separation where
  | left | right | below | above

structure Layout (n : ℕ) where
  cells : Fin n → Cell
  separates : Fin n → Fin n → Separation

abbrev Data (n : ℕ) := CVec (4*n)

def wall (i : Fin n) (j : Fin 4) : Fin (4*n) :=
  ⟨4*i.val+j.val, by
    calc
      4*i.val+j.val < 4*i.val+4 := Nat.add_lt_add_left j.isLt _
      _ = 4*(i.val+1) := by omega
      _ ≤ 4*n := Nat.mul_le_mul_left 4 i.isLt⟩

def cellChecks (i : Fin n) (axis valid : Bool) : Region (Data n) [R0] :=
  ⟨[[],[],[],[],[]], tensorMap [w,ε] =>
    letTensor labels : R0 := ∑ᵀ over [] => if valid then 1 else 0;
    letTensor r₁ : R0 := CellRows.endpoint w (wall i 0);
    letTensor r₂ : R0 := CellRows.endpoint w (wall i 1);
    letTensor z₁ : R0 := CellRows.endpoint w (wall i 2);
    letTensor z₂ : R0 := CellRows.endpoint w (wall i 3);
    letTensor radial : R0 := ∑ᵀ over [r₁,ε] => if axis then ε-|r₁| else r₁;
    letTensor width : R0 := ∑ᵀ over [r₂,r₁] => r₂-r₁;
    letTensor height : R0 := ∑ᵀ over [z₂,z₁] => z₂-z₁;
    letTensor bottom : R0 := ∑ᵀ over [z₁,ε] => z₁+ε;
    yieldTensors [labels,radial,width,bottom,height]⟩

def Separation.walls (choice : Separation) (i j : Fin n) : Fin (4*n) × Fin (4*n) :=
  match choice with
  | .left  => (wall i 1, wall j 0)
  | .right => (wall j 1, wall i 0)
  | .below => (wall i 3, wall j 2)
  | .above => (wall j 3, wall i 2)

def pairCheck (s : Layout n) (i j : Fin n) : Region (Data n) [R0] :=
  let (a,b) := (s.separates i j).walls i j
  ⟨[[]], tensorMap [w,ε] =>
    letTensor hi : R0 := CellRows.endpoint w a;
    letTensor lo : R0 := CellRows.endpoint w b;
    letTensor gap : R0 := ∑ᵀ over [lo,hi,ε] => lo-hi+ε;
    yieldTensors [gap]⟩

def checks (s : Layout n) : List (Region (Data n) [R0]) :=
  let indices := List.finRange n
  indices.map (fun i => cellChecks i (s.cells i).axis (decide (s.cells i).labelsValid)) ++ indices.flatMap (fun i =>
    (indices.filter (fun j => i < j)).map (pairCheck s i))

/-- All geometry and pair-separation checks use one table of physical endpoints. -/
def certificate (s : Layout n) : Certificate (Data n) [R0] where
  premise := ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := (checks s).foldr Region.inter ⟨[],tensorMap [_w,_ε] => yieldTensors []⟩

end AlpogeBuckmaster.Translation.CellMesh
