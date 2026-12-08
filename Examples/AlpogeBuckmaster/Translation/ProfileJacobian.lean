import Certificate.ProfileJacobian
import Translation.ProfileHessian

namespace AlpogeBuckmaster.Translation.ProfileField

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open FourierReference VelocityHessian
open VelocityProduct (readVector)
open ComplexNode.CoordinateEvaluation (sum_scalar)
open private jacobianColumn jacobianSign jacobianReal from Certificate.ProfileJacobian
open private flipSign from Certificate.ProfileHessian
open private basisQuery_eval from Auxiliary.VelocityHessian
open private hessianMask_eval from Translation.ProfileHessian
open private sumMaps_eval from Translation.FourierReferenceTensor
open private singleton_repr from Translation.OrbitEvaluationTensor
open private conjugation from Translation.FourierReference
open private spaceFlip outputFlip key_reflect from Translation.FourierReferenceDerivatives
open private mem_keyOrbit from Translation.OrbitEvaluation

noncomputable section

private theorem coordinate_value (i : Fin n) : vecCoord i 0 = i := rfl

private theorem column_eval (x : Tuple Tensor VelocityProduct.VectorJet) (i j l : Fin 3) :
    ((jacobianColumn l).eval x).get .here (vecCoord (jacobianIndex (i,j))) =
      if j = l then (readVector x i).firstV else 0 := by
  let out := jacobianIndex (i,j)
  change (∑ a : Coord [3], x.get (.next .here) a *
      ((if (out.val : ℤ)-((l.val : ℤ)+3*(a 0).val) = 0 then 1 else 0 : ℤ) : ℂ)) = _
  rw [sumVector]
  have eq (a : Fin 3) :
    (out.val : ℤ) - ((l.val : ℤ)+3*a.val) = 0 ↔ i = a ∧ j = l := by
    have same : ((jacobianIndex (a,l)).val : ℤ) = (l.val : ℤ)+3*a.val := by
      exact_mod_cast (show (jacobianIndex (a,l)).val = l.val+3*a.val from rfl)
    rw [sub_eq_zero, ← same, Int.ofNat_inj, ← Fin.ext_iff, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h : j = l
  · simp [eq, h, coordinate_value, mul_ite, readVector]
  · simp [eq, h, coordinate_value]

theorem jacobianRepresentative_eval (c : Chart) (r : Member) (w : Tensor (r.localData c))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i j : Fin 3) :
    ((jacobianRepresentative c r).eval (memberInputs c r w q σ y)).get .here
      (vecCoord (jacobianIndex (i,j))) =
      (readVector ((directionJet c r (memberPhaseHess c r) (memberReducedHess c r)).eval
        (directionInputs c r w q σ y (unitVector j) (unitVector j))) i).firstV := by
  rw [jacobianRepresentative, sumMaps_eval, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, TensorMap.pipeMaps_eval, basisQuery_eval, column_eval]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

private theorem jacobianReal_eval (x : Tuple Tensor [CVec 9]) (gateValue : ℝ) (i j : Fin 3) :
    (jacobianReal.eval (x.append (.cons (fun _ => gateValue) .nil : Tuple Tensor [R0]))).get .here
      (pairCoord i j) = gateValue * (x.get .here (vecCoord (jacobianIndex (i,j)))).re := by
  rw [singleton_repr x]
  change (∑ u : Coord [9], ∑ _ : Coord [], gateValue * (x.get .here u).re *
      ((if ((u 0).val : ℤ)-(j.val+3*i.val) = 0 then 1 else 0 : ℤ) : ℝ)) = _
  simp_rw [sum_scalar, sumVector]
  have eq (u : Fin 9) : (u.val : ℤ) - (j.val+3*i.val) = 0 ↔ u = jacobianIndex (i,j) := by
    rw [sub_eq_zero]
    have hs : (jacobianIndex (i,j)).val = j.val+3*i.val := rfl
    norm_cast
    omega
  simp [eq, mul_ite, coordinate_value, Tuple.get]

private theorem sign_eval (i j : Fin 3) :
    (jacobianSign (jacobianIndex (i,j)) : ℂ) = (frameSign i : ℂ) * frameSign j := by
  have cast (a : Fin 3) : (flipSign a : ℂ) = (frameSign a : ℂ) := by
    by_cases h : a = 0 <;> simp [flipSign, frameSign, h]
  simp only [jacobianSign, Equiv.symm_apply_apply, Int.cast_mul, cast]

/-- Finite summation of the complex key Jacobians and real projection yield
the derivative of the actual velocity field. -/
theorem shapeInfoField_jacobian (P : ShapeParams) (D : TimeFieldData) (σ : ℝ) (y v : Space) (i : Fin 3)
    (diff : ∀ κ ∈ D.keys, DifferentiableAt ℝ (keyVector P κ (D.amp κ) σ) y) :
    fderiv ℝ (shapeInfoField P D σ) y v i =
      (∑ κ ∈ D.keys, fderiv ℝ (keyVector P κ (D.amp κ) σ) y v i).re := by
  have hsum : DifferentiableAt ℝ (fun z => ∑ κ ∈ D.keys, keyVector P κ (D.amp κ) σ z) y :=
    DifferentiableAt.fun_sum diff
  change fderiv ℝ (realPartVec ∘ fun z => ∑ κ ∈ D.keys, keyVector P κ (D.amp κ) σ z) y v i = _
  rw [realPartVec.fderiv_comp_left hsum, fderiv_fun_sum diff, ContinuousLinearMap.comp_apply, sum_apply]
  change ((∑ κ ∈ D.keys, fderiv ℝ (keyVector P κ (D.amp κ) σ) y v) i).re = _
  rw [Finset.sum_apply]

/-- Local differentiability of the representatives extends to every key
used by the full field through conjugation and the Cartesian reflection. -/
theorem differentiableKeys_of_representatives (P : ShapeParams) (J : GivenJetData) (σ : ℝ)
    (conj : ConjugateKeys P J.model) (flip : FlipKeys P J.model)
    (reps : ∀ κ ∈ J.keys, ∀ x, KnotZero.planeOf x ∉ mirrorKnots P J.model →
      DifferentiableAt ℝ (keyVector P κ (J.model.amp κ) σ) x)
    (y : Space) (hn : KnotZero.planeOf y ∉ mirrorKnots P J.model) :
    ∀ κ ∈ J.model.keys, DifferentiableAt ℝ (keyVector P κ (J.model.amp κ) σ) y := by
  let D := J.model
  have model_keys : D.keys = J.keys.biUnion keyOrbit := orbitClosure_biUnion J.keys
  have conj_diff (k : FieldKey) (hk : k ∈ D.keys)
      (h : DifferentiableAt ℝ (keyVector P k (D.amp k) σ) y) :
      DifferentiableAt ℝ (keyVector P k.negKey (D.amp k.negKey) σ) y := by
    rw [show keyVector P k.negKey (D.amp k.negKey) σ =
      conjugation ∘ keyVector P k (D.amp k) σ from funext (conj k hk σ)]
    exact conjugation.toContinuousLinearMap.differentiableAt.comp y h
  have flip_diff (k : FieldKey) (hk : k ∈ D.keys)
      (h : DifferentiableAt ℝ (keyVector P k (D.amp k) σ) (flipPoint y)) :
      DifferentiableAt ℝ (keyVector P k.flipKey (D.amp k.flipKey) σ) y := by
    rw [key_reflect P D flip k hk σ]
    exact outputFlip.toContinuousLinearMap.differentiableAt.comp y
      (h.comp y spaceFlip.toContinuousLinearMap.differentiableAt)
  intro k hk
  obtain ⟨r,hr,orbit⟩ := Finset.mem_biUnion.mp (model_keys ▸ hk)
  have sub (u : FieldKey) (hu : u ∈ keyOrbit r) : u ∈ D.keys :=
    model_keys.symm ▸ Finset.mem_biUnion.mpr ⟨r,hr,hu⟩
  have rIn := sub r (mem_keyOrbit.mpr (Or.inl rfl))
  have fIn := sub r.flipKey (mem_keyOrbit.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have displaced := flip_diff r rIn (reps r hr _ (outsideMirror_flip hn))
  rcases mem_keyOrbit.mp orbit with h | h | h | h
  · rw [h]
    exact reps r hr y hn
  · rw [h]
    exact conj_diff r rIn (reps r hr y hn)
  · rw [h]
    exact displaced
  · rw [h]
    exact conj_diff r.flipKey fIn displaced

def RepresentativeJacobians (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) : Prop :=
  let P := movedShapeParams c rs w.val q
  let D := (givenJets c rs w.val).model
  ∀ (pre : List Member) (r : Member) (post : List Member), rs = pre ++ r :: post →
    ∀ σ y i j, KnotZero.planeOf y ∉ mirrorKnots P D →
    (((jacobianRepresentative c) r).eval (memberInputs c r
      ((gather c r (common c + (pre.map Member.width).sum) (.here : Slot [Data c rs] _)).eval
        (.cons w.val .nil)) q σ y)).get .here (vecCoord (jacobianIndex (i,j))) =
      fderiv ℝ (keyVector P r.paperKey (D.amp r.paperKey) σ) y (unitVector j) i

attribute [local irreducible] TensorMap.eval

theorem givenJacobianMap_eval_of_reps (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space)
    (rep : RepresentativeJacobians c rs w q)
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (hn : KnotZero.planeOf y ∉ mirrorKnots (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (diff : ∀ κ ∈ (givenJets c rs w.val).model.keys, DifferentiableAt ℝ
      (keyVector (movedShapeParams c rs w.val q) κ ((givenJets c rs w.val).model.amp κ) σ) y)
    (i j : Fin 3) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ((givenJacobianMap c rs).eval (hessianInputs c rs w.val q σ y)).get .here (pairCoord i j) =
      fderiv ℝ (shapeInfoField P D σ) y (unitVector j) i := by
  intro P D
  rw [givenJacobianMap, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, hessianMask_eval, jacobianReal_eval,
    ite_eq_right hn, one_mul, shapeInfoField_jacobian P D σ y (unitVector j) i diff]
  congr 1
  apply orbitAllMap_eval_at c rs w _ _ q σ y _ ((frameSign i : ℂ) * frameSign j)
    (fun k z => fderiv ℝ (keyVector P k (D.amp k) σ) z (unitVector j) i)
  · intro x
    rw [diagonalReflector_eval, sign_eval]
  · intro pre r post heq x hx
    rcases hx with rfl | rfl
    · exact rep pre r post heq σ _ i j hn
    · exact rep pre r post heq σ _ i j (outsideMirror_flip hn)
  · intro k hk x
    exact gradient_conjugate_basis P D conj k hk σ x i j
  · intro k hk x
    exact gradient_flip_basis P D flip k hk σ x i j

end
end AlpogeBuckmaster.Translation.ProfileField
