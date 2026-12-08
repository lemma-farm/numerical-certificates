import Certificate.AssemblyRowFunctionalNativePair
import Translation.RowGram
import Translation.TreeCandidateProgramTools
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode CellPolynomials TreeCandidate.Program
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open private gateC gateR gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

private def gateN (i j : ℕ) : ℂ := (((if (i : ℤ) - j = 0 then 1 else 0 : ℤ) : ℝ) : ℂ)

private theorem gateN_eq (i j : Fin n) : gateN i.val j.val = if i = j then 1 else 0 := by
  simpa only [gateN, gateC, gateR] using gateC_eq i j

private theorem retrieve (a : Tensor (CMat n n)) (i j : Fin n) :
    (∑ u : Coord [n,n], a u * gateN i.val (u 0).val * gateN j.val (u 1).val) = a (pairCoord i j) := by
  rw [sumMatrix]
  change (∑ r : Fin n, ∑ z : Fin n, a (pairCoord r z) * gateN i.val r.val * gateN j.val z.val) = _
  simp [gateN_eq, mul_ite]

def cellPolyFromMatrix (d : ℕ) (x : Tensor (CMat (d+1) (d+1))) : CellPoly :=
  ⟨d, fun i j => x (pairCoord i j)⟩

theorem rowPairKernel_at (a : Tensor (CMat (d+1) (d+1))) (b : Tensor (CMat (e+1) (e+1)))
    (K : CellBox) (o : Coord []) :
    ((rowPairKernel d e).eval (.cons a (.cons b (.cons (fun _ => K.r₁) (.cons (fun _ => K.r₂)
      (.cons (fun _ => K.z₁) (.cons (fun _ => K.z₂) .nil))))))).get .here o =
        polynomialPairing K (cellPolyFromMatrix d a) (cellPolyFromMatrix e b) := by
  let r := (radialMoments (d+e) .here (.next .here)).eval (endpoints K.r₁ K.r₂)
  let z := (verticalMoments (d+e) .here (.next .here)).eval (endpoints K.z₁ K.z₂)
  change (∑ u : Coord [d+1,d+1], ∑ v : Coord [e+1,e+1], ∑ x : Coord [d+e+1,d+e+1],
      ∑ y : Coord [d+e+1,d+e+1],
      a u * starRingEnd ℂ (b v) * ((r x * z y : ℝ) : ℂ) *
        gateN (u 0).val (x 0).val * gateN (v 0).val (x 1).val *
        gateN (u 1).val (y 0).val * gateN (v 1).val (y 1).val) = _
  have last (u : Coord [d+1,d+1]) (v : Coord [e+1,e+1]) (x : Coord [d+e+1,d+e+1]) :
      (∑ y : Coord [d+e+1,d+e+1],
        a u * starRingEnd ℂ (b v) * ((r x * z y : ℝ) : ℂ) *
          gateN (u 0).val (x 0).val * gateN (v 0).val (x 1).val *
          gateN (u 1).val (y 0).val * gateN (v 1).val (y 1).val) =
      a u * starRingEnd ℂ (b v) * ((r x * z (pairCoord ((u 1).castLE (by change d + 1 ≤ d + e + 1; omega))
        ((v 1).castLE (by change e + 1 ≤ d + e + 1; omega))) : ℝ) : ℂ) * gateN (u 0).val (x 0).val * gateN (v 0).val (x 1).val :=
    retrieve _ ((u 1).castLE (by change d + 1 ≤ d + e + 1; omega)) ((v 1).castLE (by change e + 1 ≤ d + e + 1; omega))
  have second (u : Coord [d+1,d+1]) (v : Coord [e+1,e+1]) :
      (∑ x : Coord [d+e+1,d+e+1],
        a u * starRingEnd ℂ (b v) * ((r x * z (pairCoord ((u 1).castLE (by change d + 1 ≤ d + e + 1; omega))
          ((v 1).castLE (by change e + 1 ≤ d + e + 1; omega))) : ℝ) : ℂ) * gateN (u 0).val (x 0).val * gateN (v 0).val (x 1).val) =
      a u * starRingEnd ℂ (b v) * ((r (pairCoord ((u 0).castLE (by change d + 1 ≤ d + e + 1; omega))
        ((v 0).castLE (by change e + 1 ≤ d + e + 1; omega))) * z (pairCoord ((u 1).castLE (by change d + 1 ≤ d + e + 1; omega))
        ((v 1).castLE (by change e + 1 ≤ d + e + 1; omega))) : ℝ) : ℂ) :=
    retrieve _ ((u 0).castLE (by change d + 1 ≤ d + e + 1; omega)) ((v 0).castLE (by change e + 1 ≤ d + e + 1; omega))
  simp_rw [last, second, sumMatrix]
  unfold polynomialPairing
  simp_rw [Fintype.sum_prod_type]
  rfl

variable {P : TensorTy}

def rowPairView (a : Values P (CMat (d+1) (d+1))) (b : Values P (CMat (e+1) (e+1)))
    (rlo rhi zlo zhi : Values P R0) : Values P C0 :=
  (collect (.cons a (.cons b (.cons rlo (.cons rhi (.cons zlo (.cons zhi .nil))))))).pipeMaps
    (rowPairKernel d e)

theorem rowPairView_at (a : Values P (CMat (d+1) (d+1))) (b : Values P (CMat (e+1) (e+1)))
    (rlo rhi zlo zhi : Values P R0) (w : Tensor P) (K : CellBox)
    (hrlo : read rlo w = fun _ => K.r₁) (hrhi : read rhi w = fun _ => K.r₂)
    (hzlo : read zlo w = fun _ => K.z₁) (hzhi : read zhi w = fun _ => K.z₂) (o : Coord []) :
    read (rowPairView a b rlo rhi zlo zhi) w o =
      polynomialPairing K (cellPolyFromMatrix d (read a w)) (cellPolyFromMatrix e (read b w)) := by
  unfold rowPairView TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval]
  simp only [collect_cons_eval, collect_nil_eval, hrlo, hrhi, hzlo, hzhi]
  exact rowPairKernel_at _ _ _ o

end
end AlpogeBuckmaster.Translation.AssemblyRows
