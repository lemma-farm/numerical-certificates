import Translation.AssemblyRowFunctionalNativeOwnScalar
import Translation.AssemblyRowFunctionalNativeFacesContract
import Translation.WeightEnclosureReductionPrograms
import Translation.CellReductionPivotPolynomial
import Translation.AssemblyRowOwnMoments

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode CellPolynomials TreeCandidate.Program
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open CellReductionCredit (ScalarMap scalarAt scalarCoord scalarAt_eval constant)
open CellReductionPivot (Poly)
open EnergyLeaf
noncomputable section

def rowTestPolynomial (test : Values P (CMat (d+1) (d+1))) (w : Tensor P) : CellPoly :=
  ⟨d, fun i j => read test w (pairCoord i j)⟩

/-- A separable contraction reads a matrix and both axis moment columns once. -/
def rowSeparableView (test : Values P (CMat (d+1) (d+1)))
    (radial height : Fin (d+1) → ScalarMap P) : RowComplexMap P :=
  ((test.pairMaps ((WeightEnclosure.Cumulative.scalarVector (d+1) radial).pairMaps
    (WeightEnclosure.Cumulative.scalarVector (d+1) height))).pairMaps
      (constant 1)).pipeMaps (faceRowContract d)

theorem rowSeparableView_eval (test : Values P (CMat (d+1) (d+1)))
    (radial height : Fin (d+1) → ScalarMap P) (w : Tensor P) :
    rowComplexAt (rowSeparableView test radial height) w =
      ∑ i, ∑ j, starRingEnd ℂ ((rowTestPolynomial test w).coef i j) *
        (↑(scalarAt (radial i) w * scalarAt (height j) w) : ℂ) := by
  unfold rowComplexAt rowSeparableView TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval,
    TensorMap.pairMaps_eval, readTuple test w,
    WeightEnclosure.Cumulative.scalarVector_eval _ _ _ _ (fun i => scalarAt_eval (radial i) w),
    WeightEnclosure.Cumulative.scalarVector_eval _ _ _ _ (fun i => scalarAt_eval (height i) w),
    scalarAt_eval]
  change ((faceRowContract d).eval
    (.cons (read test w) (.cons (fun o => scalarAt (radial (o 0)) w)
      (.cons (fun o => scalarAt (height (o 0)) w) (.cons (fun _ => scalarAt (constant 1) w) .nil))))).get
    .here scalarCoord = _
  refine (faceRowContract_eval (read test w) (fun i => scalarAt (radial i) w)
    (fun j => scalarAt (height j) w) (scalarAt (constant 1) w) scalarCoord).trans ?_
  simp [rowTestPolynomial]
  rfl

/-- Integrate a coefficient table against independently compiled physical polynomial factors. -/
def rowMomentView (test : Values P (CMat (d+1) (d+1)))
    (rlo rhi zlo zhi : ScalarMap P) (radial height : Fin (d+1) → Poly P) : RowComplexMap P :=
  rowSeparableView test (fun i => (radial i).moment rlo rhi) (fun j => (height j).moment zlo zhi)

theorem rowMomentView_eval (test : Values P (CMat (d+1) (d+1)))
    (rlo rhi zlo zhi : ScalarMap P) (radial height : Fin (d+1) → Poly P) (w : Tensor P)
    (hr : scalarAt rlo w ≤ scalarAt rhi w) (hz : scalarAt zlo w ≤ scalarAt zhi w) :
    rowComplexAt (rowMomentView test rlo rhi zlo zhi radial height) w =
      separatedMoment (scalarAt rlo w) (scalarAt rhi w) (scalarAt zlo w) (scalarAt zhi w)
        (fun i j => starRingEnd ℂ ((rowTestPolynomial test w).coef i j))
        (fun i => (radial i).decode w) (fun j => (height j).decode w) := by
  simp only [rowMomentView, rowSeparableView_eval, Poly.moment_eq _ _ _ w hr,
    Poly.moment_eq _ _ _ w hz, separatedMoment, edgeMoment, hr, hz, ite_true]

end
end AlpogeBuckmaster.Translation.AssemblyRows
