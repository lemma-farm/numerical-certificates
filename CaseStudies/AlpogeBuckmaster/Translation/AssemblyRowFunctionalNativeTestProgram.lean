import Translation.AssemblyRowFunctionalNativeTestShape
import Translation.AssemblyRowFunctionalNativePair
import Translation.AssemblyGammaNativeCertificate
import Translation.TreeGaugeStack
import Translation.CellReductionCreditScalar

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly
open CellReductionCredit (constant scalarAt constant_eval)
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

private def shapeMask (P : TensorTy) (radial vertical d : ℕ) : Values P (Mat (d+1) (d+1)) :=
  TreeGaugePhysical.stackRows fun i =>
    TreeGaugePhysical.stackScalars fun j =>
      constant (if radial < i.val ∨ vertical < j.val then 1 else 0)

private def maskedCoefficients (d : ℕ) :
    TensorMap [Mat (d+1) (d+1), CMat (d+1) (d+1)] [CMat (d+1) (d+1)] :=
  tensorMap [coeffMask, test] =>
    letTensor coef : CMat (d+1) (d+1) := ∑ᵀ (i,j) over [coeffMask[i,j] as b, test[i,j] as z] =>
      Expr.toComplex b * z;
    yieldTensors [coef]

private theorem maskedCoefficients_at (mask : Tensor (Mat (d+1) (d+1)))
    (test : Tensor (CMat (d+1) (d+1))) (i j : Fin (d+1)) :
    ((maskedCoefficients d).eval (.cons mask (.cons test .nil))).get .here (pairCoord i j) =
      (mask (pairCoord i j) : ℂ) * test (pairCoord i j) := by
  change (∑ u : Coord [d+1,d+1], ∑ v : Coord [d+1,d+1],
    (mask u : ℂ) * test v * gateC i (u 0) * gateC j (u 1) * gateC i (v 0) * gateC j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin (d+1), ∑ y : Fin (d+1), ∑ u : Fin (d+1), ∑ v : Fin (d+1),
    (mask (pairCoord x y) : ℂ) * test (pairCoord u v) * gateC i x * gateC j y * gateC i u * gateC j v) = _
  simp [gateC_eq, mul_ite]

private def forbidden (test : Values P (CMat (d+1) (d+1))) (radial vertical : ℕ) :
    Values P (CMat (d+1) (d+1)) :=
  ((shapeMask P radial vertical d).pairMaps test).pipeMaps (maskedCoefficients d)

private theorem forbidden_at (test : Values P (CMat (d+1) (d+1))) (radial vertical : ℕ)
    (w : Tensor P) (o : Coord [d+1,d+1]) :
    read (forbidden test radial vertical) w o =
      testShapeTable (cellPolyFromMatrix d (read test w)) radial vertical o := by
  let i : Fin (d+1) := o 0
  let j : Fin (d+1) := o 1
  have eta : pairCoord i j = o := by
    funext z
    exact Fin.cases rfl (fun z => Fin.cases rfl (fun z => z.elim0) z) z
  rw [← eta, forbidden, read_pairKernel, maskedCoefficients_at, shapeMask,
    TreeGaugePhysical.stackRows_read, TreeGaugePhysical.stackScalars_read]
  change (scalarAt (constant (if radial < i.val ∨ vertical < j.val then 1 else 0)) w : ℂ) *
    read test w (pairCoord i j) = if radial < i.val ∨ vertical < j.val then read test w (pairCoord i j) else 0
  by_cases h : radial < i.val ∨ vertical < j.val <;> simp [h]

open AssemblyGamma.NativeCertificate (vanish) in
def testShapeRegion (test : Values P (CMat (d+1) (d+1))) (radial vertical : ℕ) :
    Region P (AssemblyGamma.NativeCertificate.Tests 0) :=
  vanish (forbidden test radial vertical)

open AssemblyGamma.NativeCertificate (Tested vanish_sound) in
theorem testShapeRegion_sound (test : Values P (CMat (d+1) (d+1))) (radial vertical : ℕ)
    (w : Tensor P) (h : Tested (testShapeRegion test radial vertical) w) :
    TreeGauge.EntriesVanish (testShapeTable (cellPolyFromMatrix d (TreeCandidate.Program.read test w))
      radial vertical) := by
  have pass := vanish_sound (forbidden test radial vertical) w h
  exact (congrArg TreeGauge.EntriesVanish (funext (forbidden_at test radial vertical w))).mp pass

end
end AlpogeBuckmaster.Translation.AssemblyRows
