import Certificate.TreeLeaves
import Auxiliary.TreePivot

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode
open ComplexNode (CMat)
noncomputable section

private def deltaC (a b : ℤ) : ℂ := (((if a - b = 0 then 1 else 0 : ℤ) : ℝ) : ℂ)

private theorem deltaC_eq (a b : ℤ) : deltaC a b = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [deltaC, sub_eq_zero, h]

private theorem deltaC_fin (a b : Fin n) : deltaC a.val b.val = if a = b then 1 else 0 := by
  simp [deltaC_eq, Fin.ext_iff.symm]

theorem gatherRows_eval (address : Tensor (Flags rows)) (embedding : Tensor (CMat total width))
    (r : Fin rows) (j : Fin width) (k : Fin total) (hk : address (vecCoord r) = k.val) :
    ((gatherRows rows total width).eval (.cons address (.cons embedding .nil))).get .here (pairCoord r j) =
      embedding (pairCoord k j) := by
  change (∑ a : Coord [rows], ∑ b : Coord [total,width],
    deltaC (b 0).val (address a) * embedding b * deltaC r.val (a 0).val * deltaC j.val (b 1).val) = _
  simp_rw [sumVector, sumMatrix]
  change (∑ a : Fin rows, ∑ b : Fin total, ∑ c : Fin width,
    deltaC b.val (address (vecCoord a)) * embedding (pairCoord b c) * deltaC r.val a.val * deltaC j.val c.val) = _
  simp only [deltaC_fin, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [hk, deltaC_fin, ite_mul]

theorem maskCellPiece_eval (part : Tensor (Flags rows)) (form : Tensor (CMat rows rows))
    (left right : ℤ) (a b : Fin rows) :
    ((maskCellPiece rows left right).eval (.cons part (.cons form .nil))).get .here (pairCoord a b) =
      if part (vecCoord a) = left ∧ part (vecCoord b) = right then form (pairCoord a b) else 0 := by
  change (∑ u : Coord [rows], ∑ v : Coord [rows], ∑ w : Coord [rows,rows],
    deltaC (part u) left * deltaC (part v) right * form w * deltaC a.val (u 0).val * deltaC b.val (v 0).val *
      deltaC a.val (w 0).val * deltaC b.val (w 1).val) = _
  simp_rw [sumVector, sumMatrix]
  change (∑ u : Fin rows, ∑ v : Fin rows, ∑ x : Fin rows, ∑ y : Fin rows,
    deltaC (part (vecCoord u)) left * deltaC (part (vecCoord v)) right * form (pairCoord x y) *
      deltaC a.val u.val * deltaC b.val v.val * deltaC a.val x.val * deltaC b.val y.val) = _
  simp only [deltaC_fin, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases ha : part (vecCoord a) = left <;> by_cases hb : part (vecCoord b) = right <;>
    simp [deltaC_eq, ha, hb]

private def productEntry (p : Tensor (CMat rows width)) (q : Tensor (CMat rows rows))
    (o : Coord [rows,width]) : ℂ :=
  ∑ a : Coord [rows,rows], ∑ b : Coord [rows,width], q a * p b * deltaC (o 0).val (a 0).val *
    deltaC (a 1).val (b 0).val * deltaC (o 1).val (b 1).val

private theorem productEntry_eval (p : Tensor (CMat rows width)) (q : Tensor (CMat rows rows))
    (a : Fin rows) (j : Fin width) :
    productEntry p q (pairCoord a j) = ∑ b : Fin rows, q (pairCoord a b) * p (pairCoord b j) := by
  unfold productEntry
  simp_rw [sumMatrix]
  change (∑ u : Fin rows, ∑ v : Fin rows, ∑ x : Fin rows, ∑ y : Fin width,
    q (pairCoord u v) * p (pairCoord x y) * deltaC a.val u.val * deltaC v.val x.val * deltaC j.val y.val) = _
  simp [deltaC_fin, mul_ite]

private def deltaId (a b : ℤ) : ℝ := ((if a - b = 0 then 1 else 0 : ℤ) : ℝ)

private theorem deltaId_eq (a b : ℤ) : deltaId a b = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [deltaId, sub_eq_zero, h]

private abbrev deltaR (a b : Fin n) : ℝ := deltaId a.val b.val

private theorem deltaR_fin (a b : Fin n) : deltaR a b = if a = b then 1 else 0 := by
  simp [deltaR, deltaId_eq, Fin.ext_iff.symm]

theorem realPullback_eval (p : Tensor (CMat rows width)) (q : Tensor (CMat rows rows))
    (scale : Nat) (i j : Fin width) :
    ((realPullback rows width scale).eval (.cons p (.cons q .nil))).get .here (pairCoord i j) =
      (scale : ℝ) * (∑ a : Fin rows, star (p (pairCoord a i)) *
        ∑ b : Fin rows, q (pairCoord a b) * p (pairCoord b j)).re := by
  change (∑ u : Coord [rows,width], ∑ v : Coord [rows,width],
    ((scale : ℤ) : ℝ) * (star (p u) * productEntry p q v).re * deltaR i (u 1) *
      deltaR (u 0) (v 0) * deltaR j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ a : Fin rows, ∑ b : Fin width, ∑ c : Fin rows, ∑ d : Fin width,
    ((scale : ℤ) : ℝ) * (star (p (pairCoord a b)) * productEntry p q (pairCoord c d)).re *
      deltaR i b * deltaR a c * deltaR j d) = _
  simp [deltaR_fin, mul_ite, productEntry_eval, Complex.re_sum, Finset.mul_sum]

theorem signedNull_eval (p : Tensor (Mat width width)) (positive : Bool) (i j : Fin width) :
    ((signedNull width positive).eval (.cons p .nil)).get .here (pairCoord i j) =
      if positive then p (pairCoord i j) else -p (pairCoord i j) := by
  have select (f : Tensor (Mat width width)) :
      (∑ u : Coord [width,width], f u * deltaR i (u 0) * deltaR j (u 1)) = f (pairCoord i j) := by
    rw [sumMatrix]
    change (∑ a : Fin width, ∑ b : Fin width, f (pairCoord a b) * deltaR i a * deltaR j b) = _
    simp [deltaR_fin, mul_ite]
  cases positive with
  | false => exact select (fun u => -p u)
  | true => exact select p

theorem matchLeafOwners_eval (owner partner : Tensor (Flags leaves)) (l r : Fin leaves)
    (h : partner (vecCoord l) = r.val) :
    ((matchLeafOwners leaves).eval (.cons owner (.cons partner .nil))).get .here (vecCoord l) =
      if owner (vecCoord l) = owner (vecCoord r) then 1 else 0 := by
  change (∑ a : Coord [leaves], ∑ b : Coord [leaves], ∑ c : Coord [leaves],
    deltaId (partner b) (c 0).val * deltaId (owner a) (owner c) * deltaR l (a 0) * deltaR l (b 0)) = _
  simp_rw [sumVector]
  change (∑ a : Fin leaves, ∑ b : Fin leaves, ∑ c : Fin leaves,
    deltaId (partner (vecCoord b)) c.val * deltaId (owner (vecCoord a)) (owner (vecCoord c)) *
      deltaR l a * deltaR l b) = _
  simp_rw [← Finset.sum_mul]
  simp only [deltaR_fin, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (∑ c : Fin leaves, deltaId (partner (vecCoord l)) c.val *
    deltaId (owner (vecCoord l)) (owner (vecCoord c))) = _
  rw [h]
  change (∑ c : Fin leaves, deltaR r c * deltaId (owner (vecCoord l)) (owner (vecCoord c))) = _
  rw [← deltaId_eq]
  simp only [deltaR_fin, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end
end AlpogeBuckmaster.Translation.SignedTree
