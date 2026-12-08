import Translation.AssemblyEliminationBandProjection
import Translation.AssemblyEliminationFields

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CellCert.CellAnalysis
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
open private pad shiftR from Translation.AssemblyEliminationFields
noncomputable section

set_option maxHeartbeats 700000

def resizePoly (d : ℕ) (shift : Bool) : Values (PolyTensor d) (PolyTensor (d+1)) :=
  tensorMap [a] =>
    letTensor b : PolyTensor (d+1) := ∑ᵀ (i,j) over [a[h,k] as z] =>
      δ[h+.integer (if shift then 1 else 0),i] * δ[k,j] * z;
    yieldTensors [b]

private abbrev polynomial (a : Tensor (PolyTensor d)) : Coeff d := fun i j => a (pairCoord i j)

theorem resizePoly_at (shift : Bool) (a : Tensor (PolyTensor d)) (i j : Fin (d+2)) :
    TreeCandidate.Program.read (resizePoly d shift) a (pairCoord i j) =
      (if shift then shiftR (polynomial a) else pad (polynomial a)) i j := by
  cases shift
  · change (∑ u : Coord [d+1,d+1], gateC (u 0).castSucc i * gateC (u 1).castSucc j * a u) = _
    rw [sumMatrix]
    change (∑ x : Fin (d+1), ∑ y : Fin (d+1),
      gateC x.castSucc i * gateC y.castSucc j * a (pairCoord x y)) = _
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [gateC_eq, pad]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [gateC_eq, pad, mul_ite]
      · simp [gateC_eq, pad, mul_ite, ite_mul]
  · change (∑ u : Coord [d+1,d+1], gateC (u 0).succ i * gateC (u 1).castSucc j * a u) = _
    rw [sumMatrix]
    change (∑ x : Fin (d+1), ∑ y : Fin (d+1),
      gateC x.succ i * gateC y.castSucc j * a (pairCoord x y)) = _
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) i <;> simp [gateC_eq, shiftR]
    · refine Fin.cases ?_ (fun i => ?_) i <;> simp [gateC_eq, shiftR, mul_ite, ite_mul]

private def scaleRadius (n : ℕ) : TensorMap [PolyTensor n,PolyTensor n,R0,R0] [PolyTensor n] :=
  tensorMap [p,q,rlo,rhi] =>
    letTensor out : PolyTensor n := ∑ᵀ (i,j) over [p[i,j] as x,q[i,j] as y,rlo,rhi] =>
      Expr.toComplex ((rhi+rlo)/2)*x + Expr.toComplex ((rhi-rlo)/2)*y;
    yieldTensors [out]

private theorem scaleRadius_eval (p q : Tensor (PolyTensor n)) (rlo rhi : ℝ) (i j : Fin (n+1)) :
    ((scaleRadius n).eval (.cons p (.cons q (.cons (fun _ => rlo) (.cons (fun _ => rhi) .nil))))).get
      .here (pairCoord i j) =
      ((rhi+rlo)/2 : ℝ) • p (pairCoord i j) + ((rhi-rlo)/2 : ℝ) • q (pairCoord i j) := by
  let c : ℂ := ((rhi+rlo)/2 : ℝ)
  let h : ℂ := ((rhi-rlo)/2 : ℝ)
  change (∑ a : Coord [n+1,n+1], ∑ b : Coord [n+1,n+1], ∑ _ : Coord [], ∑ _ : Coord [],
    (c*p a + h*q b) * gateC i (a 0) * gateC j (a 1) * gateC i (b 0) * gateC j (b 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin (n+1), ∑ y : Fin (n+1), ∑ u : Fin (n+1), ∑ v : Fin (n+1),
    ∑ _ : Coord [], ∑ _ : Coord [],
    (c*p (pairCoord x y) + h*q (pairCoord u v)) * gateC i x * gateC j y * gateC i u * gateC j v) = _
  simp [Coord, gateC_eq, mul_ite, Complex.real_smul, c, h]

/-- Multiply the reference-coordinate polynomial by physical radius. -/
def radiusPoly (f : Values P (PolyTensor d)) (lo hi : Values P R0) :
    Values P (PolyTensor (d+1)) :=
  (collect (.cons (f.pipeMaps (resizePoly d false)) (.cons (f.pipeMaps (resizePoly d true))
    (.cons lo (.cons hi .nil))))).pipeMaps (scaleRadius (d+1))

theorem radiusPoly_at (f : Values P (PolyTensor d)) (lo hi : Values P R0) (w : Tensor P)
    (B : CellBox) (l : TreeCandidate.Program.read lo w = fun _ => B.r₁)
    (h : TreeCandidate.Program.read hi w = fun _ => B.r₂) (i j : Fin (d+2)) :
    TreeCandidate.Program.read (radiusPoly f lo hi) w (pairCoord i j) =
      mulRadius B (polynomial (TreeCandidate.Program.read f w)) i j := by
  change ((radiusPoly f lo hi).eval (.cons w .nil)).get .here (pairCoord i j) = _
  unfold radiusPoly
  rw [TensorMap.pipeMaps_eval]
  simp only [collect_cons_eval, collect_nil_eval, read_pipeMaps, l, h]
  have scale := scaleRadius_eval (TreeCandidate.Program.read (resizePoly d false) (TreeCandidate.Program.read f w))
    (TreeCandidate.Program.read (resizePoly d true) (TreeCandidate.Program.read f w)) B.r₁ B.r₂ i j
  refine scale.trans ?_
  rw [resizePoly_at false, resizePoly_at true]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyElimination
