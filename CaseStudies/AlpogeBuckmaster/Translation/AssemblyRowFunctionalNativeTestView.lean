import Translation.AssemblyRowFunctionalNativePair
import Translation.AssemblyRowFunctionalNativeBandViews

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates ComplexNode
open TreeCandidate.Program (read Values)
open Breakdown.CertCell NativeBand
open private componentPoly from Translation.RowValues
open private collect from Translation.AssemblyRowCrossCoefficients
noncomputable section

private theorem exactPad (p : CellPoly) (eq : p.deg = d) :
    AssemblyElimination.ofCoeff (crossPad p eq.le) = p := by
  subst d
  cases p with
  | mk d coef =>
    unfold AssemblyElimination.ofCoeff
    congr 1
    funext i j
    simp [crossPad, collect]

/-- Degree of the signed row-field slice, including the decoder's zero extension. -/
def rowTestViewDegree (s : RowFamily.Layout n) (K : Fin n) (label : CellMesh.Key) (t : ℕ) : ℕ :=
  ((RowFamily.findBlock s K label).map fun b =>
    if t < (RowFamily.block s b).tests then (RowFamily.block s b).degree else 0).getD 0

theorem rowTestViewDegree_eq (s : RowFamily.Layout n) (w : Tensor (RowFamily.Data s))
    (K : Fin n) (label : CellMesh.Key) (t : ℕ) (a : Fin 3) :
    ((RowFamily.decodeRows s w).testField K label t a).deg = rowTestViewDegree s K label t := by
  cases h : RowFamily.findBlock s K label with
  | none => simp [RowFamily.decodeRows, rowTestViewDegree, h, CellPoly.zero]
  | some b =>
    by_cases ht : t < (RowFamily.block s b).tests <;>
      simp [RowFamily.decodeRows, rowTestViewDegree, h, RowFamily.testPoly, ht, componentPoly, CellPoly.zero]

/-- Test coefficients at the declared degree for the physical moment programs. -/
def rowTestView (s : RowFamily.Layout n) (view : Values P (RowFamily.Data s))
    (K : Fin n) (label : CellMesh.Key) (t : ℕ) (a : Fin 3) :
    Coefficients P (rowTestViewDegree s K label t) :=
  rowCoefficientTerm s view K label t a _

theorem rowTestView_at (s : RowFamily.Layout n) (view : Values P (RowFamily.Data s))
    (w : Tensor P) (K : Fin n) (label : CellMesh.Key) (t : ℕ) (a : Fin 3) :
    cellPolyFromMatrix (rowTestViewDegree s K label t) (read (rowTestView s view K label t a) w) =
      (RowFamily.decodeRows s (read view w)).testField K label t a := by
  let h := rowTestViewDegree_eq s (read view w) K label t a
  change AssemblyElimination.ofCoeff (tableCoeff (read (rowCoefficientTerm s view K label t a _) w)) = _
  rw [rowCoefficientTerm_read _ _ _ _ _ _ _ _ h.le, exactPad _ h]

def modelViewDegree (s : InstanceModel.Layout n) (K : Fin n) (field : InstanceModel.Field)
    (label : ℤ × ℤ) (component : ℕ) : ℕ :=
  ((InstanceModel.findBlock s K field label).map fun b =>
    if component < (InstanceModel.block s b).field.components then
      (InstanceModel.block s b).degree else 0).getD 0

theorem modelViewDegree_eq (s : InstanceModel.Layout n) (w : Tensor (InstanceModel.Data s))
    (K : Fin n) (field : InstanceModel.Field) (label : ℤ × ℤ) (component : ℕ) :
    (InstanceModel.polynomial s w K field label component).deg =
      modelViewDegree s K field label component := by
  unfold InstanceModel.polynomial modelViewDegree
  cases InstanceModel.findBlock s K field label with
  | none => rfl
  | some b =>
    by_cases h : component < (InstanceModel.block s b).field.components <;>
      simp [InstanceModel.blockPolynomial, h, CellPoly.zero]

def modelView (s : InstanceModel.Layout n) (view : Values P (InstanceModel.Data s))
    (K : Fin n) (field : InstanceModel.Field) (label : ℤ × ℤ) (component : ℕ) :
    Coefficients P (modelViewDegree s K field label component) :=
  modelCoefficientTerm s view K field label component _

theorem modelView_at (s : InstanceModel.Layout n) (view : Values P (InstanceModel.Data s))
    (w : Tensor P) (K : Fin n) (field : InstanceModel.Field) (label : ℤ × ℤ) (component : ℕ) :
    cellPolyFromMatrix _ (read (modelView s view K field label component) w) =
      InstanceModel.polynomial s (read view w) K field label component := by
  let h := modelViewDegree_eq s (read view w) K field label component
  change AssemblyElimination.ofCoeff (tableCoeff (read (modelCoefficientTerm s view K field label component _) w)) = _
  rw [modelCoefficientTerm_read _ _ _ _ _ _ _ _ h.le, exactPad _ h]

end
end AlpogeBuckmaster.Translation.AssemblyRows
