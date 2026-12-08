import Translation.ComplexCoordinatesPivot
import Translation.ComplexCoordinatesColumns
import Translation.ComplexEnclosureSigns
import Translation.ComplexEnclosureRows
import Translation.ComplexEnclosureForms

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode
open Breakdown.CertCell.Certificate (ComplexNodeData CoordinateRealification PassesComplexNodeEnclosure SignedTree)
noncomputable section
variable {n pos neg width nodes cols : ℕ}

/-- The row, form, and pivot checks share the node's matrices, indices, and factor. -/
structure EnclosureTables (n pos neg width : ℕ) where
  row : RowsTables n pos neg
  realIndex : Tensor (Flags n)
  imagIndex : Tensor (Flags n)
  imagSign : Tensor (Vec n)
  factor : ℝ
  assembled : Tensor (Mat width width)
  front : Tensor (Mat width width)
  treePivot : Tensor (Flags width)
  treeSlack : Tensor (Vec width)

def EnclosureTables.coordinates (d : EnclosureTables n pos neg width) : Tensor (CMat n width) :=
  ((ComplexNode.coordinates n width).eval (.cons d.realIndex (.cons d.imagIndex (.cons d.imagSign .nil)))).get .here

def EnclosureTables.forms (d : EnclosureTables n pos neg width) : ComplexFormTables n width where
  coords := d.coordinates
  input := d.row.input
  base := d.row.base
  pivot := d.row.pivots
  radius := d.row.radius
  E := d.row.E
  F := d.row.F
  assembled := d.assembled
  front := d.front
  factor := d.factor

/-- Decode the paper node, retaining the complex and column indices of the row tables. -/
def EnclosureTables.decode {A B : Type} (d : EnclosureTables n pos neg width)
    (coord : A ⊕ B ≃ Fin width) : ComplexNodeData A B where
  Index := Fin n
  indexFintype := inferInstance
  Pos := Fin pos
  posFintype := inferInstance
  Neg := Fin neg
  negFintype := inferInstance
  coords := decodeCoordinates (Equiv.refl _) coord d.realIndex d.imagIndex d.imagSign
  factor := d.factor
  input i j := d.row.input (pairCoord i j)
  base i j := d.row.base (pairCoord i j)
  pivot := Finset.univ.filter d.row.pivot
  pivotValue i := d.row.pivotValue (vecCoord i)
  weight i := d.row.weight (vecCoord i)
  radius i := d.row.radius (vecCoord i)
  posColumns i c := d.row.plusCols (pairCoord i c)
  negColumns i c := d.row.minusCols (pairCoord i c)

/-- The finite checks for one complex node, using its tree's negative column table. -/
structure EnclosureChecks {A B : Type} (T : SignedTree A B) (ν : T.Node)
    (d : EnclosureTables n pos neg width) (coord : A ⊕ B ≃ Fin width)
    (node : T.Node ≃ Fin nodes) (col : T.Column ≃ Fin cols)
    (placeRe placeIm : Tensor (Flags neg)) : Prop where
  indices : OptionalCoordinateChecks width d.realIndex d.imagIndex
  rows : ∀ ε : ℝ, 0 < ε → allPositive [[n],[n,n],[n,n],[n]] (d.row.eval ε)
  errors : ErrorChecks d.row.E d.row.F
  forms : ComplexFormChecks d.forms
  pivots : PivotTransportChecks d.realIndex d.imagIndex d.imagSign d.row.pivots
    d.row.pivotValue d.row.radius d.treePivot d.treeSlack d.factor
  columns : ColumnPlacementChecks (node ν).val
    (projectedPlacementTables T d.factor node coord col d.coordinates d.row.minusCols placeRe placeIm)

attribute [local irreducible] RowsTables.eval ErrorChecks ComplexFormChecks PivotTransportChecks ColumnPlacementChecks

/-- The checked complex tables imply the paper enclosure at the linked tree node. -/
theorem passesComplexNodeEnclosure {A B : Type} [Fintype A] [Fintype B]
    (T : SignedTree A B) (ν : T.Node) (d : EnclosureTables n pos neg width)
    (coord : A ⊕ B ≃ Fin width) (node : T.Node ≃ Fin nodes) (col : T.Column ≃ Fin cols)
    (placeRe placeIm : Tensor (Flags neg))
    (assembled : ∀ i j, d.assembled (pairCoord (coord i) (coord j)) = T.nodeInput ν i j)
    (front : ∀ i j, d.front (pairCoord (coord i) (coord j)) = T.front ν i j)
    (pivotImage : ∀ k, k ∈ T.pivots ν ↔ d.treePivot (vecCoord (coord k)) ≠ 0)
    (slack : ∀ k, T.slack ν k = d.treeSlack (vecCoord (coord k)))
    (checks : EnclosureChecks T ν d coord node col placeRe placeIm) :
    PassesComplexNodeEnclosure T ν (d.decode coord)
      (decodeFormError (Equiv.refl _) d.row.E) (decodeFormError (Equiv.refl _) d.row.F) := by
  classical
  let D := d.decode coord
  let row : D.Index ≃ Fin n := Equiv.refl (Fin n)
  let E := decodeFormError row d.row.E
  let F := decodeFormError row d.row.F
  change PassesComplexNodeEnclosure T ν D E F
  have memPivot (j : Fin n) : j ∈ Finset.univ.filter d.row.pivot ↔ d.row.pivot j := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have pivot (j : D.Index) : j ∈ D.pivot ↔ d.row.pivots (vecCoord (row j)) ≠ 0 :=
    memPivot (row j)
  obtain ⟨coordinate, pivots, slackBound⟩ := complexPivotFields_of_checks T ν D row coord
    d.realIndex d.imagIndex d.imagSign d.row.pivots d.row.pivotValue d.row.radius d.treePivot d.treeSlack
    rfl pivot pivotImage (fun _ => rfl) (fun _ => rfl) slack checks.pivots
  obtain ⟨inputSelfAdjoint, baseSelfAdjoint, weightPositive⟩ := rowSigns_of_checks row d.row
    D.input D.base D.weight (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) checks.rows
  obtain ⟨eNonneg, eSymm, fNonneg, fSymm⟩ := errorFields_of_checks row d.row.E d.row.F
    E F (fun _ _ => rfl) (fun _ _ => rfl) checks.errors
  have hcoords (i : D.Index) (k : A ⊕ B) :
      d.coordinates (pairCoord (row i) (coord k)) = D.coords.matrix i k := by
    have same : @CoordinateRealification.matrix D.Index (A ⊕ B) D.coords (Classical.decEq _) i k =
        D.coords.matrix i k := by
      unfold CoordinateRealification.matrix
      split_ifs <;> rfl
    exact (coordinates_matrix (Equiv.refl (Fin n)) coord d.realIndex d.imagIndex d.imagSign i k).trans same
  obtain ⟨factorNonneg, inputLower, frontUpper⟩ :=
    complexForms_of_checks T ν D row coord d.forms hcoords
      (fun _ _ => rfl) (fun _ _ => rfl) pivot (fun _ => rfl) assembled front rfl checks.forms
  exact {
    coordinates := coordinate
    factor_nonneg := factorNonneg
    input_self_adjoint := inputSelfAdjoint
    base_self_adjoint := baseSelfAdjoint
    weight_pos := weightPositive
    input_error_nonneg := eNonneg
    input_error_symm := eSymm
    front_error_nonneg := fNonneg
    front_error_symm := fSymm
    row_bound := rowBound_of_checks D E F d.row row (Equiv.refl _) (Equiv.refl _)
      (fun _ _ => rfl) (fun _ _ => rfl) pivot (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) checks.rows
    input_lower := inputLower
    front_upper := frontUpper
    pivots_eq := pivots
    slack_le := slackBound
    columns := complexColumns_of_checks T ν D row coord (Equiv.refl _) node col
      d.coordinates d.row.minusCols placeRe placeIm hcoords (fun _ _ => rfl) checks.columns }

end
end AlpogeBuckmaster.Translation.ComplexNode
