import Translation.WeightDerivativeEvaluation
import Translation.WeightDerivativeBoundaryTransfer

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CellCert.GivenFields Breakdown.CertCell.Instance
open NumericalCertificates RealNode ComplexNode
open scoped ContDiff NNReal
noncomputable section

open Classical in
/-- Maximum of finite arithmetic bounds from the original polynomial tables
incident to a Cartesian query. The value is zero for an empty family. -/
def packedBranchMaximum (P : ChartParams) (s : ScalarBlock width) (w : Tensor (CVec width))
    (decay : ℕ) (y : Space) (value : ScalarJet → ℝ) : ℝ :=
  let S := decodeScalar s decay w
  let cells := (Finset.univ : Finset (ScalarCellIndex S)).filter fun b => b.InClosure P y
  let peak : ℝ≥0 := cells.sup fun b => (value (packedCell P s w decay b.1 b.2.1.val b.2.2.val)).toNNReal
  peak

private theorem le_packedBranchMaximum (P : ChartParams) (s : ScalarBlock width)
    (w : Tensor (CVec width)) (decay : ℕ) (y : Space) (value : ScalarJet → ℝ)
    (b : ScalarCellIndex (decodeScalar s decay w)) (hb : b.InClosure P y) :
    value (packedCell P s w decay b.1 b.2.1.val b.2.2.val) ≤ packedBranchMaximum P s w decay y value := by
  classical
  let cells := (Finset.univ : Finset (ScalarCellIndex (decodeScalar s decay w))).filter
    fun b => b.InClosure P y
  let f (i : ScalarCellIndex (decodeScalar s decay w)) :=
    value (packedCell P s w decay i.1 i.2.1.val i.2.2.val)
  have mem : b ∈ cells := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  calc
    f b ≤ ((f b).toNNReal : ℝ) := by rw [Real.coe_toNNReal']; exact le_max_left _ _
    _ ≤ (((cells.sup fun i => (f i).toNNReal) : ℝ≥0) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun i => (f i).toNNReal) mem

private theorem packedBranchMaximum_nonneg (P : ChartParams) (s : ScalarBlock width)
    (w : Tensor (CVec width)) (decay : ℕ) (y : Space) (value : ScalarJet → ℝ) :
    0 ≤ packedBranchMaximum P s w decay y value :=
  NNReal.coe_nonneg _

theorem packedGradientBound_nonzero (P : ChartParams) (s : ScalarBlock width)
    (w : Tensor (CVec width)) (decay : ℕ) (y : Space) (hL : 0 < P.L0) (hy : y ≠ 0)
    (hS : IsJoinedScalar n (decodeScalar s decay w)) :
    ‖fderiv ℝ ((decodeScalar s decay w).eval P) y‖ ≤
      packedBranchMaximum P s w decay y (fun J => jetGradientNorm J y) := by
  obtain zero | ⟨b,hb,heq⟩ := scalarEval_fderiv_at_incident_cell hL hS hy
  · rw [zero,norm_zero]
    exact packedBranchMaximum_nonneg P s w decay y _
  · have eq : (packedCell P s w decay b.1 b.2.1.val b.2.2.val).value = (b.jet P).value :=
      packedCell_value P s w decay b.1 b.2.1.val b.2.2.val
    rw [heq,← eq,← jetGradientNorm_eq (packedCell_sound P s w decay _ _ _ hL) hy]
    exact le_packedBranchMaximum P s w decay y (fun J => jetGradientNorm J y) b hb

/-- The convolution fields have a verified constant core. On the other
points use the maximum of the finite incident Hessian bounds. -/
def packedHessianBound (P : ChartParams) (s : ScalarBlock width) (w : Tensor (CVec width))
    (y : Space) : ℝ :=
  if y = 0 then 0 else packedBranchMaximum P s w 0 y (fun J => jetHessianUpper J y)

theorem packedHessianBound_sound (P : ChartParams) (s : ScalarBlock width)
    (w : Tensor (CVec width)) (y : Space) (hL : 0 < P.L0)
    (hS : IsJoinedScalar 2 (decodeScalar s 0 w)) {tStar : ℝ}
    (hc : IsConstantCore tStar (decodeScalar s 0 w))
    (sm : ContDiffAt ℝ 2 ((decodeScalar s 0 w).eval P) y) :
    ‖iteratedFDeriv ℝ 2 ((decodeScalar s 0 w).eval P) y‖ ≤ packedHessianBound P s w y := by
  by_cases hy : y = 0
  · subst y
    have core := (scalarEval_core_derivatives hL hS hc rfl).2
    simp [packedHessianBound,core]
  · rw [packedHessianBound,ite_eq_right hy]
    obtain ⟨b,hb,_,_,heq⟩ := scalarEval_derivatives_at_incident_cell hL hS hy sm
    have eq : (packedCell P s w 0 b.1 b.2.1.val b.2.2.val).value = (b.jet P).value :=
      packedCell_value P s w 0 b.1 b.2.1.val b.2.2.val
    rw [heq,← eq]
    exact (jetHessianUpper_sound (packedCell_sound P s w 0 _ _ _ hL) nonOrigin_open (y := y) hy).trans
      (le_packedBranchMaximum P s w 0 y (fun J => jetHessianUpper J y) b hb)

end
end AlpogeBuckmaster.Translation.WeightEnclosure
