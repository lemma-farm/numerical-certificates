import Translation.CellReductionCreditNativeDatum
import Translation.TreeGaugeMoments
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode EnergyLeaf
open TreeCandidate TreeCandidate.Program
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula Breakdown.CellCert.CellCoordinates
open CellReductionCredit (wallTuple faceBounds faceBounds_eval faceTuple)
open private selectedRow selectedRow_eval from Translation.CellReductionCreditNativeDatum
open TensorMap (pipeMaps_eval)
noncomputable section

abbrev Walls := [R0,R0,R0,R0]

/-- Select one unweighted side basis row and read the geometry from its
cell walls. All test data are views of the parent tensor. -/
structure FaceRow (P : TensorTy) (terms : ℕ) where
  walls : TensorMap [P] Walls
  tag : Fin 4
  basisDegree : ℕ
  degree : Fin (basisDegree+1)
  fits : degree.val+1 ≤ terms
  basis : Values P (BasisCoefficients basisDegree)

def FaceRow.radial (a : FaceRow P terms) : Bool :=
  decide (a.tag.val < 2)

def FaceRow.bounds (a : FaceRow P terms) : TensorMap [P] Walls :=
  a.walls.pipeMaps (faceBounds a.tag)

def FaceRow.low (a : FaceRow P terms) : Values P R0 :=
  a.bounds.pipeMaps (.ret (.cons (.next (.next .here)) .nil))

def FaceRow.high (a : FaceRow P terms) : Values P R0 :=
  a.bounds.pipeMaps (.ret (.cons (.next (.next (.next .here))) .nil))

def FaceRow.level (a : FaceRow P terms) : Values P R0 :=
  a.bounds.pipeMaps (.ret (.cons .here .nil))

private def pad (n m : ℕ) : Values (Vec n) (Vec m) :=
  tensorMap [v] =>
    letTensor padded : Vec m := ∑ᵀ (i) over [v[j] as x] => δ[j,i]*x;
    yieldTensors [padded]

def FaceRow.coefficients (a : FaceRow P terms) : Values P (Vec terms) :=
  a.basis.pipeMaps ((selectedRow a.degree).pipeMaps (pad (a.degree.val+1) terms))

def FaceRow.face (a : FaceRow P terms) (B : CellBox) : FaceSegment :=
  CellCalculusLayout.face B CellCalculusLayout.intervalCoef a.tag

def FaceRow.pressure (a : FaceRow P terms) (B : CellBox) : TreeGauge.PressureFace :=
  let f := a.face B
  ⟨f.radial,f.level,f.lo,f.hi,f.testCoef,a.degree.val⟩

theorem FaceRow.bounds_eval (a : FaceRow P terms) (w : Tensor P) (B : CellBox)
    (same : a.walls.eval (.cons w .nil) = wallTuple B) :
    a.bounds.eval (.cons w .nil) = faceTuple (a.face B) := by
  rw [FaceRow.bounds, pipeMaps_eval, same]
  exact faceBounds_eval _ _ _

theorem FaceRow.low_at (a : FaceRow P terms) (w : Tensor P) (B : CellBox)
    (same : a.walls.eval (.cons w .nil) = wallTuple B) (o : Coord []) :
    Program.read a.low w o = (a.face B).lo := by
  unfold FaceRow.low Program.read
  rw [pipeMaps_eval, a.bounds_eval w B same]
  rfl

theorem FaceRow.high_at (a : FaceRow P terms) (w : Tensor P) (B : CellBox)
    (same : a.walls.eval (.cons w .nil) = wallTuple B) (o : Coord []) :
    Program.read a.high w o = (a.face B).hi := by
  unfold FaceRow.high Program.read
  rw [pipeMaps_eval, a.bounds_eval w B same]
  rfl

theorem FaceRow.level_at (a : FaceRow P terms) (w : Tensor P) (B : CellBox)
    (same : a.walls.eval (.cons w .nil) = wallTuple B) (o : Coord []) :
    Program.read a.level w o = (a.face B).level := by
  unfold FaceRow.level Program.read
  rw [pipeMaps_eval, a.bounds_eval w B same]
  rfl

private theorem pad_at (v : Tensor (Vec n)) (i : Fin m) :
    Program.read (pad n m) v (vecCoord i) =
      if h : i.val < n then v (vecCoord ⟨i.val,h⟩) else 0 := by
  change (∑ u : Coord [n], ((if ((u 0).val : ℤ) - i.val = 0 then 1 else 0 : ℤ) : ℝ) * v u) = _
  exact sum_delta_vector v i.val

private theorem readPipe (f : Values P A) (g : Values A B) (w : Tensor P) :
    Program.read (f.pipeMaps g) w = Program.read g (Program.read f w) := by
  unfold Program.read
  rw [pipeMaps_eval, readTuple f w]
  rfl

/-- Exact pressure coefficients on the checked physical face, including
all zero padding beyond its selected degree. -/
theorem FaceRow.coefficient_at (a : FaceRow P terms) (w : Tensor P) (B : CellBox)
    (box : IsCellBox B)
    (checked : CellBasis.Checked (Program.read a.basis w) 0 (a.face B).lo (a.face B).hi)
    (j : Fin terms) :
    Program.read a.coefficients w (vecCoord j) =
      if j.val < (a.pressure B).degree+1
        then (a.pressure B).testCoef (a.pressure B).degree j.val else 0 := by
  rw [FaceRow.coefficients, readPipe, readPipe, pad_at]
  by_cases hj : j.val < a.degree.val+1
  · rw [dite_eq_left hj]
    let index : Fin (a.degree.val+1) := ⟨j.val,hj⟩
    have selected : Program.read (selectedRow a.degree) (Program.read a.basis w) (vecCoord index) =
        Program.read a.basis w (pairCoord a.degree (index.castLE a.degree.isLt)) :=
      selectedRow_eval a.degree _ index
    rw [selected]
    have h := CellBasis.rowPoly_canonical (CellCalculusLayout.face_width box a.tag)
      (fun x _ => by simp) checked a.degree
    rw [show (fun x : ℝ => x^(0 : ℕ)) = fun _ => 1 from funext fun x => pow_zero x] at h
    have coeff := congrArg (fun p : Polynomial ℝ => p.coeff j.val) h
    have j_in_basis : j.val < a.basisDegree+1 := lt_of_lt_of_le hj a.degree.isLt
    simp only [CellBasis.rowPoly_coeff, dite_eq_left j_in_basis] at coeff
    change Program.read a.basis w (pairCoord a.degree (index.castLE a.degree.isLt)) =
      if j.val < a.degree.val+1 then (a.face B).testCoef a.degree j.val else 0
    rw [ite_eq_left hj]
    exact coeff
  · rw [dite_eq_right hj]
    change 0 = if j.val < a.degree.val+1 then _ else 0
    rw [ite_eq_right hj]

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
