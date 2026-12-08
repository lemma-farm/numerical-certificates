import Translation.TreeGaugeStack
import Translation.CellReductionCreditScalar
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyRows.RowMapProgram
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open CellReductionCredit (ScalarMap scalarAt)
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

private def zipComplex (r c : ℕ) : TensorMap [Mat r c, Mat r c] [CMat r c] :=
  tensorMap [re, im] =>
    letTensor out : CMat r c := ∑ᵀ (i,j) over [re[i,j] as a, im[i,j] as b] => Expr.pair a b;
    yieldTensors [out]

private theorem zipComplex_at (a b : Tensor (Mat r c)) (i : Fin r) (j : Fin c) :
    ((zipComplex r c).eval (.cons a (.cons b .nil))).get .here (pairCoord i j) =
      (⟨a (pairCoord i j), b (pairCoord i j)⟩ : ℂ) := by
  change (∑ u : Coord [r,c], ∑ v : Coord [r,c],
    (⟨a u, b v⟩ : ℂ) * gateC i (u 0) * gateC j (u 1) * gateC i (v 0) * gateC j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin r, ∑ y : Fin c, ∑ u : Fin r, ∑ v : Fin c,
    (⟨a (pairCoord x y), b (pairCoord u v)⟩ : ℂ) * gateC i x * gateC j y * gateC i u * gateC j v) = _
  simp [gateC_eq, mul_ite]

/-- Compile entry programs into a rectangular complex matrix in the assigned native order. -/
def stack (f : Fin r → Fin c → ScalarMap P × ScalarMap P) : Values P (CMat r c) :=
  let re := TreeGaugePhysical.stackRows (fun i => TreeGaugePhysical.stackScalars (fun j => (f i j).1))
  let im := TreeGaugePhysical.stackRows (fun i => TreeGaugePhysical.stackScalars (fun j => (f i j).2))
  (re.pairMaps im).pipeMaps (zipComplex r c)

theorem stack_at (f : Fin r → Fin c → ScalarMap P × ScalarMap P) (w : Tensor P)
    (i : Fin r) (j : Fin c) :
    read (stack f) w (pairCoord i j) = (⟨scalarAt (f i j).1 w, scalarAt (f i j).2 w⟩ : ℂ) := by
  rw [stack, read_pairKernel, zipComplex_at]
  simp only [TreeGaugePhysical.stackRows_read, TreeGaugePhysical.stackScalars_read]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyRows.RowMapProgram
