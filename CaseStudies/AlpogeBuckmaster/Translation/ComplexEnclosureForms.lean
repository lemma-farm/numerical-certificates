import Auxiliary.ComplexEnclosureForms
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode Matrix
open Breakdown.CellCert.Finite Breakdown.CertCell.Certificate
noncomputable section
variable {I J : Type*}
attribute [local irreducible] ComplexFormTables.eval

def decodeFormError (row : I ≃ Fin n) (M : Tensor (Mat n n)) : Matrix I I ℝ :=
  fun i j => M (pairCoord (row i) (row j))

private theorem quad_of_entries [Fintype I] (row : I ≃ Fin n) (a : Matrix I I ℝ)
    (m : Tensor (Mat n n)) (h : ∀ i j, m (pairCoord (row i) (row j)) = a i j)
    (x : I → ℝ) :
    tableQuad m (x ∘ row.symm) = quadValue a x := by
  simp only [tableQuad, Function.comp_apply]
  rw [← row.sum_comp (fun i => ∑ j : Fin n,
    x (row.symm i) * m (pairCoord i j) * x (row.symm j))]
  simp only [Equiv.symm_apply_apply, quadValue, dotProduct, Matrix.mulVec,
    Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← row.sum_comp (fun j => x i * m (pairCoord (row i) j) * x (row.symm j))]
  simp [h]

private theorem quad_realRestriction [Fintype I] [Fintype J]
    (C : Matrix I J ℂ) (m : Matrix I I ℂ) (x : J → ℝ) :
    quadValue (realRestriction C m) x =
      (star (C *ᵥ ofRealVec x) ⬝ᵥ (m *ᵥ (C *ᵥ ofRealVec x))).re := by
  have hstar : star (ofRealVec x) = ofRealVec x := by
    funext i
    exact Complex.conj_ofReal (x i)
  calc
    _ = (ofRealVec x ⬝ᵥ ((Cᴴ * m * C) *ᵥ ofRealVec x)).re := by
      simp only [quadValue, realRestriction, ofRealVec, dotProduct, Matrix.mulVec, Matrix.map_apply,
        Finset.mul_sum, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero]
    _ = _ := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, hstar]

private theorem scaled_quad [Fintype I] (a : Matrix I I ℝ) (t : ℝ) (x : I → ℝ) :
    quadValue (t • a) x = t * quadValue a x := by
  rw [quadValue, quadValue, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem projected_of_entries [Fintype J] (row : I ≃ Fin n) (coord : J ≃ Fin width)
    (d : ComplexFormTables n width) (C : Matrix I J ℂ)
    (h : ∀ i k, d.coords (pairCoord (row i) (coord k)) = C i k) (x : J → ℝ) (i : I) :
    d.project (x ∘ coord.symm) (row i) = (C *ᵥ ofRealVec x) i := by
  simp only [ComplexFormTables.project, Function.comp_apply]
  rw [← coord.sum_comp (fun k => d.coords (pairCoord (row i) k) * (x (coord.symm k) : ℂ))]
  simp [h, Matrix.mulVec, dotProduct, ofRealVec]

private theorem complex_quad_of_entries [Fintype I] [Fintype J]
    (row : I ≃ Fin n) (m : Matrix I I ℂ) (C : Matrix I J ℂ)
    (a : Fin n → Fin n → ℂ) (h : ∀ i j, a (row i) (row j) = m i j)
    (y : Fin n → ℂ) (x : J → ℝ) (hy : ∀ i, y (row i) = (C *ᵥ ofRealVec x) i) :
    complexQuad a y = quadValue (realRestriction C m) x := by
  rw [quad_realRestriction]
  generalize (C *ᵥ ofRealVec x) = z at hy ⊢
  unfold complexQuad
  rw [← row.sum_comp (fun i => ∑ j : Fin n, (star (y i) * a i j * y j).re)]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, ← mul_assoc, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← row.sum_comp (fun j => (star (y (row i)) * a (row i) j * y j).re)]
  simp only [h, hy]

open Classical in
/-- The form residuals give the factor sign and both paper inequalities for the linked tree node. -/
theorem complexForms_of_checks {A B : Type} [Fintype A] [Fintype B]
    (T : SignedTree A B) (ν : T.Node) (D : ComplexNodeData A B)
    (row : D.Index ≃ Fin n) (coord : A ⊕ B ≃ Fin width) (d : ComplexFormTables n width)
    (hcoords : ∀ i k, d.coords (pairCoord (row i) (coord k)) = D.coords.matrix i k)
    (hinput : ∀ i j, d.input (pairCoord (row i) (row j)) = D.input i j)
    (hbase : ∀ i j, d.base (pairCoord (row i) (row j)) = D.base i j)
    (hpivot : ∀ i, i ∈ D.pivot ↔ d.pivot (vecCoord (row i)) ≠ 0)
    (hradius : ∀ i, d.radius (vecCoord (row i)) = D.radius i)
    (hassembled : ∀ i j, d.assembled (pairCoord (coord i) (coord j)) = T.nodeInput ν i j)
    (hfront : ∀ i j, d.front (pairCoord (coord i) (coord j)) = T.front ν i j)
    (hfactor : d.factor = D.factor) (checks : ComplexFormChecks d) :
    0 ≤ D.factor ∧
    (∀ x, quadValue (haveI := D.indexFintype;
        D.factor • realRestriction D.coords.matrix D.input) x
      ≤ quadValue (T.nodeInput ν) x + D.factor * (haveI := D.indexFintype;
        quadValue (decodeFormError row d.E) (fun i => ‖(D.coords.matrix *ᵥ ofRealVec x) i‖))) ∧
    (∀ x, quadValue (T.front ν) x
      ≤ quadValue (haveI := D.indexFintype; D.factor • realRestriction D.coords.matrix
          (D.base - complexDiagonal (Finset.univ \ D.pivot) D.radius)) x
        + D.factor * (haveI := D.indexFintype;
          quadValue (decodeFormError row d.F) (fun i => ‖(D.coords.matrix *ᵥ ofRealVec x) i‖))) := by
  classical
  let _ : Fintype D.Index := D.indexFintype
  let o : Coord [] := fun u => Fin.elim0 u
  have pass (x : Fin width → ℝ) (ε : ℝ) (hε : 0 < ε) :=
    (complexForms_positive (d.eval x ε)).1 (checks x ε hε)
  have adjusted (i j : D.Index) :
      d.adjustedBase (row i) (row j) =
        (D.base - complexDiagonal (Finset.univ \ D.pivot) D.radius) i j := by
    simp only [ComplexFormTables.adjustedBase, hbase, hradius, Matrix.sub_apply, complexDiagonal,
      pivotDiagonal, Matrix.map_apply, Matrix.diagonal_apply, Finset.mem_sdiff, Finset.mem_univ,
      true_and, hpivot, not_not, Equiv.apply_eq_iff_eq, ← ite_and]
  have error_eq (m : Tensor (Mat n n)) (x : A ⊕ B → ℝ) :
      tableQuad m (fun i => ‖d.project (x ∘ coord.symm) i‖) =
        quadValue (decodeFormError row m) (fun i => ‖(D.coords.matrix *ᵥ ofRealVec x) i‖) := by
    have h := projected_of_entries row coord d D.coords.matrix hcoords x
    convert quad_of_entries row (decodeFormError row m) m (fun _ _ => rfl)
      (fun i => ‖(D.coords.matrix *ᵥ ofRealVec x) i‖) using 2
    funext i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrArg norm (h (row.symm i))
  refine ⟨?_, ?_, ?_⟩
  · apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have h := (pass (fun _ => 0) ε hε).2.2 o
    rwa [complexFactor_eval, hfactor] at h
  · intro x
    have margin : 0 ≤ tableQuad d.assembled (x ∘ coord.symm) +
        d.factor * (tableQuad d.E (fun i => ‖d.project (x ∘ coord.symm) i‖) -
          complexQuad (fun i j => d.input (pairCoord i j)) (d.project (x ∘ coord.symm))) := by
      apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      have h := (pass (x ∘ coord.symm) ε hε).1 o
      rwa [complexInputLower_eval] at h
    rw [quad_of_entries coord _ _ hassembled, error_eq, hfactor,
      complex_quad_of_entries row D.input D.coords.matrix _ hinput _ x
        (projected_of_entries row coord d D.coords.matrix hcoords x)] at margin
    rw [scaled_quad]
    simp only [mul_sub] at margin
    linarith only [margin]
  · intro x
    have margin : 0 ≤ d.factor * (complexQuad d.adjustedBase (d.project (x ∘ coord.symm)) +
        tableQuad d.F (fun i => ‖d.project (x ∘ coord.symm) i‖)) -
        tableQuad d.front (x ∘ coord.symm) := by
      apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      have h := (pass (x ∘ coord.symm) ε hε).2.1 o
      rwa [complexFrontUpper_eval] at h
    rw [quad_of_entries coord _ _ hfront, error_eq, hfactor,
      complex_quad_of_entries row _ D.coords.matrix _ adjusted _ x
        (projected_of_entries row coord d D.coords.matrix hcoords x)] at margin
    rw [scaled_quad]
    simp only [mul_add] at margin
    linarith only [margin]

end
end AlpogeBuckmaster.Translation.ComplexNode
