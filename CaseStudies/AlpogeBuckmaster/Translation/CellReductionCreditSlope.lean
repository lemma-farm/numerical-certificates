import Translation.CellReductionCreditPlanarChecks
import Translation.CellReductionCreditScalar
import Auxiliary.TreePivot

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode Breakdown.CertCell
open CellCalculusRecord (PatchLayout)
open SignedTree (sumForms)
open private endpoint read from Translation.CellReductionCreditPlanar
open private endpoint_eval readTuple scalarTuple from Translation.CellReductionCreditPlanarChecks
open private coefficient rowSlope taperSlope from Translation.CreditPhysicalTests
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

private def slopeKernel (tests dr dz : ℕ) :
    TensorMap [CreditPatch.PhysicalTestCoefficients tests dr dz,R0,R0,R0] [R0] :=
  tensorMap [A,lo,hi,height] =>
    letTensor value : R0 := ∑ᵀ over [A[i,a,b] as x,lo,hi,height] =>
      |x| * (Expr.toReal (a+2) * |1/(hi-lo)| + Expr.toReal (b+1) * |1/height|);
    yieldTensors [value]

private theorem slopeKernel_eval (Q : Bridge.CreditPatch)
    (A : Tensor (CreditPatch.PhysicalTestCoefficients Q.testCount dr dz)) (o : Coord []) :
    ((slopeKernel Q.testCount dr dz).eval (.cons A (.cons (fun _ => Q.inner)
      (.cons (fun _ => Q.outer) (.cons (fun _ => Q.height) .nil))))).get .here o =
      CreditPatch.physicalTestSlope Q A := by
  have scalar (x : ℝ) : (∑ _ : Coord [], x) = x := by simp [Coord]
  change (∑ u : Coord [Q.testCount,dr+1,dz+1], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    Real.sqrt ((A u)^2) * (((((u 1).val : ℤ) + 2 : ℤ) : ℝ) *
      Real.sqrt ((1 / (Q.outer-Q.inner))^2) +
    (((u 2).val : ℤ) + 1 : ℤ) * Real.sqrt ((1 / Q.height)^2))) = _
  simp_rw [scalar, Real.sqrt_sq_eq_abs, sumForms]
  simp only [CreditPatch.physicalTestSlope,rowSlope,taperSlope,coefficient,NNReal.coe_sum,
    NNReal.coe_mul,NNReal.coe_add,NNReal.coe_natCast,coe_nnNorm,Real.norm_eq_abs,
    one_div,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have coordR : ((SignedTree.formCoord i a b) 1).val = a.val := rfl
  have coordZ : ((SignedTree.formCoord i a b) 2).val = b.val := rfl
  rw [coordR, coordZ]
  push_cast
  ring

/-- Compute the energy-test slope from the patch widths and physical test
coefficients on the shared parent. -/
def slopeProjection (p : PatchLayout P) : ScalarMap P :=
  (p.testCoef.pairMaps ((endpoint p 0).pairMaps ((endpoint p p.segments).pairMaps p.height))).pipeMaps
    (slopeKernel p.tests p.dr p.dz)

theorem slopeProjection_eval (p : PatchLayout P) (w : Tensor P) :
    (slopeProjection p).eval (.cons w .nil) =
      .cons (fun _ => ((p.decode w).testSlope : ℝ)) .nil := by
  have lo : (endpoint p 0).eval (.cons w .nil) =
      .cons (fun _ => (p.decode w).inner) .nil :=
    endpoint_eval p w (0 : Fin (p.segments+1))
  have hi : (endpoint p p.segments).eval (.cons w .nil) =
      .cons (fun _ => (p.decode w).outer) .nil :=
    endpoint_eval p w (Fin.last p.segments)
  apply Eq.trans (scalarAt_eval _ _)
  congr 1
  funext o
  unfold scalarAt slopeProjection
  simp only [pipeMaps_eval,pairMaps_eval,readTuple p.testCoef,lo,hi,scalarTuple p.height,Tuple.append]
  exact slopeKernel_eval (p.decode w) (p.tables w).tests scalarCoord

end
end AlpogeBuckmaster.Translation.CellReductionCredit
