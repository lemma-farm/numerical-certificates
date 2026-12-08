import Certificate.VelocityHessian
import Auxiliary.VelocityProduct
import Translation.VelocityKeyProduct
import Auxiliary.VelocityFrameHessian

namespace AlpogeBuckmaster.Translation.VelocityHessian

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape ProfileField
open VelocityProduct (Jet phaseTensor frameTensor vectorTensor readVector)
open ComplexNode.CoordinateEvaluation
open private basisQuery basisOutput from Certificate.VelocityHessian
open private sumMaps_eval from Translation.FourierReferenceTensor
open scoped ContDiff

noncomputable section

def directionInputs (c : Chart) (r : Member) (w : Tensor (r.localData c))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y v u : Space) : Tuple Tensor (DirectionQuery c r) :=
  (memberInputs c r w q σ y).append (.cons (ShiftEnclosure.vectorTensor v)
    (.cons (ShiftEnclosure.vectorTensor u) .nil))

theorem directionJet_eval (c : Chart) (r : Member) (phase : TensorMap (DirectionQuery c r) VelocityProduct.PhaseJet)
    (reduced : TensorMap (DirectionQuery c r) VelocityProduct.VectorJet)
    (w : Tensor (r.localData c)) (q : Tensor (Vec c.parameters)) (σ : ℝ) (y v u : Space)
    (hy : y ≠ 0) (P : ShapeParams) (A : KeyAmp)
    (sp : ContDiffAt ℝ 2 (keyPhase P r.paperKey σ) y)
    (sg : ∀ j, ContDiffAt ℝ 2 (VelocityProduct.reducedField P r.paperKey A j) y)
    (hp : phase.eval (directionInputs c r w q σ y v u) =
      phaseTensor (Jet.atPoint (keyPhase P r.paperKey σ) y v u))
    (hg : reduced.eval (directionInputs c r w q σ y v u) =
      vectorTensor (fun j => Jet.atPoint (VelocityProduct.reducedField P r.paperKey A j) y v u))
    (i : Fin 3) :
    readVector ((directionJet c r phase reduced).eval (directionInputs c r w q σ y v u)) i =
      ⟨keyVector P r.paperKey A σ y i, fderiv ℝ (keyVector P r.paperKey A σ) y v i,
        fderiv ℝ (keyVector P r.paperKey A σ) y u i, keyHess P r.paperKey A σ y v u i⟩ := by
  rw [directionJet, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
    TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, hp, hg]
  change readVector (VelocityProduct.product.eval ((phaseTensor _).append
    (((VelocityChart.frameJetMap).eval (VelocityChart.frameInputs y v u)).append (vectorTensor _)))) i = _
  rw [VelocityChart.frameJetMap_eval y v u hy, VelocityProduct.product_eval]
  exact VelocityProduct.keyVector_jet P r.paperKey A σ y v u hy sp sg i

private theorem index_val (i j l : Fin 3) :
    (index (i,j,l)).val = l.val+3*j.val+9*i.val := by rfl

private theorem vecCoord_zero (k : Fin n) : vecCoord k 0 = k := rfl

private theorem basisQuery_eval (c : Chart) (r : Member) (w : Tensor (r.localData c))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (j l : Fin 3) :
    (basisQuery c r j l).eval (memberInputs c r w q σ y) =
      directionInputs c r w q σ y (unitVector j) (unitVector l) := by
  let v (a : Coord [3]) (k : Fin 3) := (gate (a 0) k : ℝ)
  change (memberInputs c r w q σ y).append
    (.cons (fun a => v a j) (.cons (fun a => v a l) .nil) : Tuple Tensor [Vec 3,Vec 3]) = _
  have heq (k : Fin 3) : (fun a => v a k) = ShiftEnclosure.vectorTensor (unitVector k) := by
    funext a
    by_cases h : a 0 = k
    · simp [v, gate_eq, unitVector, PiLp.single_apply, ShiftEnclosure.vectorTensor, h]
    · simp [v, gate_eq, unitVector, PiLp.single_apply, ShiftEnclosure.vectorTensor, h]
  rw [heq j, heq l]
  rfl

private theorem basisOutput_eval (x : Tuple Tensor VelocityProduct.VectorJet)
    (i j l b d : Fin 3) :
    ((basisOutput b d).eval x).get .here (vecCoord (index (i,j,l))) =
      if (b,d) = (j,l) then (readVector x i).mixed else 0 := by
  let out := index (i,j,l)
  change (∑ a : Coord [3], x.get (.next (.next (.next .here))) a *
      ((if (out.val : ℤ) - ((d.val : ℤ) + 3*(b.val : ℤ) + 9*(a 0).val) = 0 then 1 else 0 : ℤ) : ℂ)) = _
  rw [sumVector]
  have ht (u : Fin 3) :
      (out.val : ℤ) - ((d.val : ℤ) + 3*(b.val : ℤ) + 9*u.val) = 0 ↔
        i = u ∧ j = b ∧ l = d := by
    have hd : ((index (u,b,d)).val : ℤ) = d.val + 3*(b.val : ℤ) + 9*u.val := by
      exact_mod_cast index_val u b d
    rw [sub_eq_zero, ← hd, Int.ofNat_inj, ← Fin.ext_iff, Equiv.apply_eq_iff_eq,
      Prod.mk.injEq, Prod.mk.injEq]
  simp only [ht]
  by_cases h : (b,d) = (j,l)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [readVector, mul_ite, vecCoord_zero]
  · have no (u : Fin 3) : ¬(i = u ∧ j = b ∧ l = d) := by
      rintro ⟨_, rfl, rfl⟩
      exact h rfl
    simp [h, no, vecCoord_zero]

theorem representative_eval (c : Chart)
    (jet : (r : Member) → TensorMap (DirectionQuery c r) VelocityProduct.VectorJet)
    (r : Member) (w : Tensor (r.localData c)) (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space)
    (i j l : Fin 3) :
    ((representative c jet r).eval (memberInputs c r w q σ y)).get .here (vecCoord (index (i,j,l))) =
      (readVector ((jet r).eval (directionInputs c r w q σ y (unitVector j) (unitVector l))) i).mixed := by
  rw [representative, sumMaps_eval, List.map_ofFn, List.sum_ofFn]
  let e : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv
  rw [← e.sum_comp]
  simp only [Function.comp_apply, e, Equiv.symm_apply_apply, TensorMap.pipeMaps_eval, basisQuery_eval,
    basisOutput_eval]
  rw [Finset.sum_eq_single (j,l)]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

theorem maskedMode_eval (x : Tensor (CVec 27)) (mask : ℝ) (i j l : Fin 3) :
    (maskedMode.eval (.cons x (.cons (fun _ => mask) .nil))).get .here
      (Fin.cases i (pairCoord j l)) = (mask : ℂ) * x (vecCoord (index (i,j,l))) := by
  change (∑ u : Coord [27], ∑ _ : Coord [],
    (mask : ℂ) * x u *
      ((if ((u 0).val : ℤ)-(l.val+3*j.val+9*i.val) = 0 then 1 else 0 : ℤ) : ℂ)) = _
  simp_rw [sum_scalar, sumVector]
  have eq (u : Fin 27) : (u.val : ℤ) - (l.val+3*j.val+9*i.val) = 0 ↔ u = index (i,j,l) := by
    rw [sub_eq_zero]
    have hs := index_val i j l
    norm_cast
    omega
  simp [eq, mul_ite, vecCoord_zero]

theorem maskedPhysical_eval (x : Tensor (CVec 27)) (mask : ℝ) (i j l : Fin 3) :
    (maskedPhysical.eval (.cons x (.cons (fun _ => mask) .nil))).get .here
      (Fin.cases i (pairCoord j l)) = mask * (x (vecCoord (index (i,j,l)))).re := by
  change (∑ u : Coord [27], ∑ _ : Coord [],
    mask * (x u).re * ((if ((u 0).val : ℤ)-(l.val+3*j.val+9*i.val) = 0 then 1 else 0 : ℤ) : ℝ)) = _
  simp_rw [sum_scalar, sumVector]
  have eq (u : Fin 27) : (u.val : ℤ) - (l.val+3*j.val+9*i.val) = 0 ↔ u = index (i,j,l) := by
    rw [sub_eq_zero]
    have hs := index_val i j l
    norm_cast
    omega
  simp [eq, mul_ite, vecCoord_zero]

end
end AlpogeBuckmaster.Translation.VelocityHessian
