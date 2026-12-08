import Translation.TreeRowNativeFaceTest

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode ComplexNode EnergyLeaf Breakdown.CertCell
open Breakdown.CellCert.CellFormula Breakdown.CellCert.CellAnalysis
open TreeCandidate.Program CellReductionCredit
open CellCalculusRecord (FiniteLayout)
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}

/-- Use the native side's original walls, harmonic index and checked basis
to provide the scalar terms of the row recurrence. -/
def NormalSources.ofFace (p : TreeCandidate.Static.Plan l)
    (cell : Values P Q) (tree : Values P p.Data) {K : Fin n} (r : NormalRows shift K terms)
    (coef : Values P (Vec terms)) (tag : Fin 4) (mode : ℤ)
    (basis : Values P (BasisCoefficients q)) (d : Fin (q+1)) : NormalSources P p.slaved terms :=
  let face := faceOn (l := l) cell K tag
  let lo := boxAt face 2
  let hi := boxAt face 3
  ofPackedRows p tree r coef (boxAt face 0) (constant (mode * shift.rows.azimuthOrder))
    lo hi (faceTest basis d lo) (faceTest basis d hi)

theorem NormalSources.ofFace_scalars (p : TreeCandidate.Static.Plan l)
    (cell : Values P Q) (tree : Values P p.Data) (v : Tensor P)
    {K : Fin n} (r : NormalRows shift K terms) (coef : Values P (Vec terms))
    (tag : Fin 4) (mode : ℤ) (basis : Values P (BasisCoefficients q)) (d : Fin (q+1))
    (order : (readFace (l := l) cell v K tag).lo < (readFace (l := l) cell v K tag).hi)
    (checked : CellBasis.Checked (read basis v) 0 (readFace (l := l) cell v K tag).lo
      (readFace (l := l) cell v K tag).hi) :
    let a := (ofFace p cell tree r coef tag mode basis d).decode v
    let S := readFace (l := l) cell v K tag
    a.level = S.level ∧ a.azi = azimuth shift.rows.azimuthOrder mode ∧
      a.lo = S.lo ∧ a.hi = S.hi ∧ a.loTest = S.test d S.lo ∧ a.hiTest = S.test d S.hi := by
  intro a S
  let face := faceOn (l := l) cell K tag
  have lo : scalarAt (boxAt face 2) v = S.lo := faceOn_scalar cell v K tag 2
  have hi : scalarAt (boxAt face 3) v = S.hi := faceOn_scalar cell v K tag 3
  have level : scalarAt (boxAt face 0) v = S.level := faceOn_scalar cell v K tag 0
  have azi : scalarAt (constant (P := P) (mode * shift.rows.azimuthOrder)) v =
      azimuth shift.rows.azimuthOrder mode := by
    rw [constant_eval]
    simp [azimuth]
  have test (x : ScalarMap P) := faceTest_physical basis d x v S rfl order checked
  refine ⟨level,azi,lo,hi,?_ ,?_⟩
  · change scalarAt (faceTest basis d (boxAt face 2)) v = S.test d S.lo
    rw [test,lo]
  · change scalarAt (faceTest basis d (boxAt face 3)) v = S.test d S.hi
    rw [test,hi]

end
end AlpogeBuckmaster.Translation.TreeRowNative
