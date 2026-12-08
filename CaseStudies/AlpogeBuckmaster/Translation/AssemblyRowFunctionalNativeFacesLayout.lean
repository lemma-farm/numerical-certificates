import Translation.AssemblyRowFunctionalNativeFaces
import Translation.CellReductionCreditNativeDatum

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode EnergyLeaf Polynomial
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open Breakdown.CertCell.CellCalculus
open CellReductionCredit (boxAt faceBounds wallTuple faceTuple scalarAt)
open CellReductionPivot (Poly)
open CellPolynomials (C0)
open private faceTestPoly from Translation.AssemblyRowOwnFaces
noncomputable section

/-- Both the cell walls and the physical strip bounds come from the same
four endpoint views. The side number is fixed by the layout. -/
def RowFaceGeometry.fromWalls (walls : TensorMap [P] [R0,R0,R0,R0]) (tag : Fin 4) :
    RowFaceGeometry P :=
  let face := walls.pipeMaps (faceBounds tag)
  ⟨decide (tag.val < 2), boxAt walls 0, boxAt walls 1, boxAt walls 2, boxAt walls 3,
    boxAt face 0, boxAt face 1, boxAt face 2, boxAt face 3⟩

theorem RowFaceGeometry.fromWalls_matches (walls : TensorMap [P] [R0,R0,R0,R0]) (tag : Fin 4)
    (w : Tensor P) (K : CellBox) (t : ℝ → ℝ → ℕ → ℕ → ℝ)
    (hw : walls.eval (.cons w .nil) = wallTuple K) :
    (fromWalls walls tag).Matches w K (CellCalculusLayout.face K t tag) := by
  let S := CellCalculusLayout.face K t tag
  let face := walls.pipeMaps (faceBounds tag)
  have hf : face.eval (.cons w .nil) = faceTuple S := by
    change (walls.pipeMaps (faceBounds tag)).eval (.cons w .nil) = faceTuple S
    rw [TensorMap.pipeMaps_eval, hw, CellReductionCredit.faceBounds_eval]
  constructor
  · rfl
  all_goals
    change scalarAt (boxAt _ _) w = _
    unfold scalarAt boxAt
    rw [TensorMap.pipeMaps_eval]
    first | rw [hw] | rw [hf]
    rfl

/-- The common unweighted face basis check pins the physical test polynomial. -/
theorem nativeFaceBasis_eq (a : TensorMap [P] [BasisCoefficients q]) (w : Tensor P)
    (K : CellBox) (tag : Fin 4) (box : IsCellBox K) (d : Fin (q+1)) :
    let S := CellCalculusLayout.face K CellCalculusLayout.intervalCoef tag
    CellBasis.Checked ((a.eval (.cons w .nil)).get .here) 0 S.lo S.hi →
      (Poly.basis a d.val).decode w = faceTestPoly S d.val := by
  intro S checked
  have eq := CellBasis.rowPoly_canonical
    (CellCalculusLayout.face_width (t := CellCalculusLayout.intervalCoef) box tag)
    (fun x _ => by simp) checked d
  rw [show (fun x : ℝ => x ^ (0 : ℕ)) = fun _ => 1 from funext fun x => pow_zero x] at eq
  apply faceTestTable_eq
  intro i hi
  have fit := lt_of_lt_of_le hi (Nat.succ_le_of_lt d.isLt)
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff i) eq
  simp only [CellBasis.rowPoly_coeff, dite_eq_left fit] at hc
  change basisCoefficient _ d.val i =
    CellCalculusLayout.intervalCoef (CellCalculusLayout.face K CellCalculusLayout.intervalCoef tag).lo
      (CellCalculusLayout.face K CellCalculusLayout.intervalCoef tag).hi d.val i
  simpa only [basisCoefficient, d.isLt, fit, and_self, dite_true,
    CellCalculusLayout.intervalCoef] using hc

/-- The stored gradient-side coefficient uses the component selected by its
row slot. -/
theorem nativeSideGradRow_eq (g : RowFaceGeometry P) (face : Poly P)
    (test : TensorMap [P] [CMat (d+1) (d+1)]) (w : Tensor P)
    (L : CellLayout) (φ : Fin 3 → CellPoly) (s : Fin L.segCount) (a : Fin 3) (df : ℕ)
    (hg : g.Matches w L.box (L.segment s))
    (hf : face.decode w = faceTestPoly (L.segment s) df)
    (ht : φ a = ⟨d, fun i j => ((test.eval (.cons w .nil)).get .here) (pairCoord i j)⟩)
    (o : Coord []) :
    ((nativeFaceRow g face test false).eval (.cons w .nil)).get .here o = sideGradRow L φ s a df := by
  rw [nativeFaceRow_eq g face test false w L.box (L.segment s) hg df hf, ← ht,
    ← finiteSideGradRow_eq]
  rfl

/-- The stored pressure-side coefficient uses the normal test component. -/
theorem nativeSidePresRow_eq (g : RowFaceGeometry P) (face : Poly P)
    (test : TensorMap [P] [CMat (d+1) (d+1)]) (w : Tensor P)
    (L : CellLayout) (φ : Fin 3 → CellPoly) (s : Fin L.presCount) (df : ℕ)
    (hg : g.Matches w L.box (L.presSegment s))
    (hf : face.decode w = faceTestPoly (L.presSegment s) df)
    (ht : φ (if (L.presSegment s).radial then 0 else 2) =
      ⟨d, fun i j => ((test.eval (.cons w .nil)).get .here) (pairCoord i j)⟩)
    (o : Coord []) :
    ((nativeFaceRow g face test true).eval (.cons w .nil)).get .here o = sidePresRow L φ s df := by
  rw [nativeFaceRow_eq g face test true w L.box (L.presSegment s) hg df hf, ← ht,
    ← finiteSidePresRow_eq]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyRows
