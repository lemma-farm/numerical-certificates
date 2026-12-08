import Translation.AssemblyRowConditions
import Translation.AssemblyCellBlocks
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyRows
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

variable {P : TensorTy} {rows modes : ℕ}

abbrev GramStack (m rows : ℕ) : TensorTy := ⟨.complex,[m,rows,rows]⟩

def gramCoord (a : Fin modes) (i j : Fin rows) : Coord [modes,rows,rows] :=
  Fin.cases a (Fin.cases i (Fin.cases j (fun x => x.elim0)))

private def sumGrams : TensorMap [GramStack modes rows, Vec modes] [CMat rows rows] :=
  tensorMap [gram,cost] =>
    letTensor s : CMat rows rows := ∑ᵀ (i,j) over [gram[m,i,j] as z,cost[m] as c] =>
      Expr.toComplex (1 / c) * z;
    yieldTensors [s]

private def subtract : TensorMap [CMat rows rows, CMat rows rows] [CMat rows rows] :=
  tensorMap [a,b] =>
    letTensor r : CMat rows rows := ∑ᵀ (i,j) over [a[i,j] as x,b[i,j] as y] => x-y;
    yieldTensors [r]

private def divide : TensorMap [CMat rows rows, Vec rows] [CMat rows rows] :=
  tensorMap [a,b] =>
    letTensor r : CMat rows rows := ∑ᵀ (i,j) over [a[i,j] as x,b[i] as y] => x / Expr.toComplex y;
    yieldTensors [r]

private def difference (a b : Values P (CMat rows rows)) : Values P (CMat rows rows) :=
  (a.pairMaps b).pipeMaps subtract

/-- Subtract the exact row Gram and the resolved Grams with their native
denominators. Each row reads its own tested label's two weights. -/
def weightRemainderView (weight gram : Values P (CMat rows rows))
    (test leak : Values P (Vec rows)) (strain velocity : Values P (GramStack modes rows))
    (sc vc : Values P (Vec modes)) : Values P (CMat rows rows) :=
  let g := (gram.pairMaps test).pipeMaps divide
  let h := (gram.pairMaps leak).pipeMaps divide
  let s := (strain.pairMaps sc).pipeMaps sumGrams
  let v := (velocity.pairMaps vc).pipeMaps sumGrams
  difference (difference (difference (difference weight g) s) v) h

private theorem sum3 (f : Coord [modes,rows,rows] → ℂ) :
    ∑ u, f u = ∑ a : Fin modes, ∑ i : Fin rows, ∑ j : Fin rows, f (gramCoord a i j) := by
  classical
  let key : Coord [modes,rows,rows] ≃ Fin modes × (Fin rows × Fin rows) :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun x => gramCoord x.1 x.2.1 x.2.2
      left_inv := fun x => by funext j; fin_cases j <;> rfl
      right_inv := fun _ => rfl }
  rw [← key.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  rfl

private theorem sumGrams_eval (a : Tensor (GramStack modes rows)) (v : Tensor (Vec modes)) (i j : Fin rows) :
    ((sumGrams.eval (.cons a (.cons v .nil))).get .here) (pairCoord i j) =
      ∑ k, (↑(v (vecCoord k))⁻¹ : ℂ) * a (gramCoord k i j) := by
  change (∑ u : Coord [modes,rows,rows], ∑ c : Coord [modes],
    ((1 / v c : ℝ) : ℂ) * a u * gateC i (u 1) * gateC j (u 2) * gateC (u 0) (c 0)) = _
  rw [sum3]
  simp_rw [sumVector]
  change (∑ x : Fin modes, ∑ y : Fin rows, ∑ z : Fin rows, ∑ k : Fin modes,
    ((1 / v (vecCoord k) : ℝ) : ℂ) * a (gramCoord x y z) *
      gateC i y * gateC j z * gateC x k) = _
  simp [gateC_eq, mul_ite, one_div]

private theorem difference_eval (a b : Values P (CMat rows rows)) (w : Tensor P) (i j : Fin rows) :
    read (difference a b) w (pairCoord i j) = read a w (pairCoord i j) - read b w (pairCoord i j) := by
  rw [difference, read_pairKernel]
  change (∑ u : Coord [rows,rows], ∑ v : Coord [rows,rows],
    (read a w u - read b w v) * gateC i (u 0) * gateC j (u 1) *
      gateC i (v 0) * gateC j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin rows, ∑ y : Fin rows, ∑ z : Fin rows, ∑ t : Fin rows,
    (read a w (pairCoord x y) - read b w (pairCoord z t)) *
      gateC i x * gateC j y * gateC i z * gateC j t) = _
  simp [gateC_eq, mul_ite]

private theorem divide_eval (a : Tensor (CMat rows rows)) (b : Tensor (Vec rows)) (i j : Fin rows) :
    (divide.eval (.cons a (.cons b .nil))).get .here (pairCoord i j) =
      a (pairCoord i j) / (b (vecCoord i) : ℂ) := by
  change (∑ u : Coord [rows,rows], ∑ v : Coord [rows],
    (a u / (b v : ℂ)) * gateC i (u 0) * gateC j (u 1) * gateC i (v 0)) = _
  simp_rw [sumMatrix, sumVector]
  change (∑ x : Fin rows, ∑ y : Fin rows, ∑ z : Fin rows,
    (a (pairCoord x y) / (b (vecCoord z) : ℂ)) * gateC i x * gateC j y * gateC i z) = _
  simp [gateC_eq, mul_ite]

theorem weightRemainderView_eval (weight gram : Values P (CMat rows rows))
    (test leak : Values P (Vec rows)) (strain velocity : Values P (GramStack modes rows))
    (sc vc : Values P (Vec modes)) (w : Tensor P) (i j : Fin rows) :
    read (weightRemainderView weight gram test leak strain velocity sc vc) w (pairCoord i j) =
      read weight w (pairCoord i j) - read gram w (pairCoord i j) / (read test w (vecCoord i) : ℂ) -
        (∑ k, (↑(read sc w (vecCoord k))⁻¹ : ℂ) * read strain w (gramCoord k i j)) -
        (∑ k, (↑(read vc w (vecCoord k))⁻¹ : ℂ) * read velocity w (gramCoord k i j)) -
        read gram w (pairCoord i j) / (read leak w (vecCoord i) : ℂ) := by
  simp only [weightRemainderView, difference_eval, read_pairKernel, sumGrams_eval, divide_eval]

/-- Interpret the computed subtraction on the decoded row table. The
two stacks enumerate the resolved labels in the supplied finite order. -/
theorem weightRemainderView_eq {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (A : AssemblyEntry D R) (tails : TailPolys A) (K : Fin D.mesh.count)
    (order : Fin modes ≃ D.mesh.resolved K) (w : Tensor P)
    (weight gram : Values P (CMat (A.blocks K).rowCount (A.blocks K).rowCount))
    (test leak : Values P (Vec (A.blocks K).rowCount))
    (strain velocity : Values P (GramStack modes (A.blocks K).rowCount))
    (sc vc : Values P (Vec modes))
    (weightRead : ∀ i j, read weight w (pairCoord i j) = (A.blocks K).rowWeight i j)
    (gramRead : ∀ i j, read gram w (pairCoord i j) = rowGramTable A K i j)
    (testRead : ∀ i, read test w (vecCoord i) = D.rows.testWeight K ((A.blocks K).rowLabel i))
    (leakRead : ∀ i, read leak w (vecCoord i) = (A.blocks K).leakWeight ((A.blocks K).rowLabel i))
    (strainRead : ∀ a i j, read strain w (gramCoord a i j) = tails.gram K (order a) true i j)
    (velocityRead : ∀ a i j, read velocity w (gramCoord a i j) = tails.gram K (order a) false i j)
    (scRead : ∀ a, read sc w (vecCoord a) = (A.blocks K).rowStrainCost (order a).val)
    (vcRead : ∀ a, read vc w (vecCoord a) = (A.blocks K).rowVelCost (order a).val) :
    read (weightRemainderView weight gram test leak strain velocity sc vc) w =
      weightRemainder A tails K := by
  funext o
  let i : Fin (A.blocks K).rowCount := o 0
  let j : Fin (A.blocks K).rowCount := o 1
  have eta : pairCoord i j = o := by funext j; fin_cases j <;> rfl
  rw [← eta, weightRemainderView_eval]
  simp only [weightRead, gramRead, testRead, leakRead, scRead, vcRead, strainRead, velocityRead]
  rw [order.sum_comp (fun a => (↑((A.blocks K).rowStrainCost a.val)⁻¹ : ℂ) * tails.gram K a true i j),
    order.sum_comp (fun a => (↑((A.blocks K).rowVelCost a.val)⁻¹ : ℂ) * tails.gram K a false i j)]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
