import Certificate.ProfileHessian
import Auxiliary.VelocityHessian
import Translation.VelocityHessianSemantics
import Translation.FourierReferenceDerivatives
import Translation.MirrorKnotMask
import Translation.FarFieldMeanModes
import Translation.DefectFields

namespace AlpogeBuckmaster.Translation.ProfileField

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CoerciveWeak CellCalculus Assembly
open FourierReference VelocityHessian
open private flipSign meanHead meanPlane MeanInputs from Certificate.ProfileHessian
open private singleton_repr from Translation.OrbitEvaluationTensor

noncomputable section
open Classical

def hessianInputs (c : Chart) (rs : List Member) (w : Tensor (Data c rs))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    Tuple Tensor [Data c rs,Vec c.parameters,R0,Vec 3] :=
  .cons w (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))

/-- The local replay computes one representative key outside the common
mirror-knot set. The orbit sum and knot handling are shared by both outputs. -/
def RepresentativeHessians (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) : Prop :=
  let P := movedShapeParams c rs w.val q
  let D := (givenJets c rs w.val).model
  ∀ (pre : List Member) (r : Member) (post : List Member), rs = pre ++ r :: post →
    ∀ σ y i j l, KnotZero.planeOf y ∉ mirrorKnots P D →
    (((hessianRepresentative c) r).eval (memberInputs c r
      ((gather c r (common c + (pre.map Member.width).sum) (.here : Slot [Data c rs] _)).eval
        (.cons w.val .nil)) q σ y)).get .here (vecCoord (index (i,j,l))) =
      keyHess P r.paperKey (D.amp r.paperKey) σ y (unitVector j) (unitVector l) i

private theorem sign_eval (i j l : Fin 3) :
    (hessianReflectSign (index (i,j,l)) : ℂ) = (frameSign i : ℂ) * frameSign j * frameSign l := by
  have cast (a : Fin 3) : (flipSign a : ℂ) = (frameSign a : ℂ) := by
    by_cases h : a = 0 <;> simp [flipSign, frameSign, h]
  simp only [hessianReflectSign, Equiv.symm_apply_apply, Int.cast_mul, cast]

private theorem hessianMask_eval (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    (hessianMask c rs).eval (hessianInputs c rs w.val q σ y) =
      .cons (fun _ => if KnotZero.planeOf y ∈
        mirrorKnots (movedShapeParams c rs w.val q) (givenJets c rs w.val).model then 0 else 1) .nil := by
  classical
  rw [hessianMask, TensorMap.pipeMaps_eval]
  change (knotMask c rs).eval (.cons w.val (.cons (ShiftEnclosure.vectorTensor y) .nil)) = _
  rw [singleton_repr ((knotMask c rs).eval _)]
  exact congrArg (fun f : Tensor R0 => (Tuple.cons f .nil : Tuple Tensor [R0]))
    (funext (knotMask_moved_eval c rs w q y))

private theorem eval_all_of_reps (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i j l : Fin 3)
    (rep : RepresentativeHessians c rs w q)
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (hn : KnotZero.planeOf y ∉ mirrorKnots (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ((orbitAllMap c rs (hessianRepresentative c) (diagonalReflector hessianReflectSign)).eval
      (hessianInputs c rs w.val q σ y)).get .here (vecCoord (index (i,j,l))) =
      ∑ k ∈ D.keys, keyHess P k (D.amp k) σ y (unitVector j) (unitVector l) i := by
  intro P D
  apply orbitAllMap_eval_at c rs w _ _ q σ y _ ((frameSign i : ℂ) * frameSign j * frameSign l)
    (fun k x => keyHess P k (D.amp k) σ x (unitVector j) (unitVector l) i)
  · intro x
    rw [diagonalReflector_eval, sign_eval]
  · intro pre r post heq x hx
    exact rep pre r post heq σ x i j l (hx.elim (· ▸ hn) (· ▸ outsideMirror_flip hn))
  · intro k hk x
    exact hessian_conjugate_basis P D conj k hk σ x i j l
  · intro k hk x
    exact hessian_flip_basis P D flip k hk σ x i j l

private theorem eval_mode_of_reps (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (ξ : Harmonic) (σ : ℝ) (y : Space) (i j l : Fin 3)
    (rep : RepresentativeHessians c rs w q)
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (hn : KnotZero.planeOf y ∉ mirrorKnots (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ((orbitModeMap c rs ξ (hessianRepresentative c) (diagonalReflector hessianReflectSign)).eval
      (hessianInputs c rs w.val q σ y)).get .here (vecCoord (index (i,j,l))) =
      ∑ k ∈ matchingKeys 19 D ξ, keyHess P k (D.amp k) σ y (unitVector j) (unitVector l) i := by
  intro P D
  apply orbitModeMap_eval_at c rs w _ _ q ξ σ y _ ((frameSign i : ℂ) * frameSign j * frameSign l)
    (fun k x => keyHess P k (D.amp k) σ x (unitVector j) (unitVector l) i)
  · intro x
    rw [diagonalReflector_eval, sign_eval]
  · intro pre r post heq x hx
    rcases hx with rfl | rfl
    · exact rep pre r post heq σ _ i j l hn
    · exact rep pre r post heq σ _ i j l (outsideMirror_flip hn)
  · intro k hk x
    exact hessian_conjugate_basis P D conj k hk σ x i j l
  · intro k hk x
    exact hessian_flip_basis P D flip k hk σ x i j l

private theorem output_eq {k : Kind} (u v : Tuple Tensor [⟨k,[3,3,3]⟩])
    (h : ∀ i j l, u.get .here (Fin.cases i (pairCoord j l)) = v.get .here (Fin.cases i (pairCoord j l))) :
    u = v := by
  rw [singleton_repr u, singleton_repr v]
  congr 1
  funext a
  have eta : Fin.cases (a 0) (pairCoord (a 1) (a 2)) = a := by
    funext b
    exact Fin.cases rfl (fun b => Fin.cases rfl (fun b => Fin.cases rfl (fun b => Fin.elim0 b) b) b) b
  rw [← eta]
  exact h (a 0) (a 1) (a 2)

private theorem maskedPhysical_apply (x : Tuple Tensor [CVec 27]) (d : ℝ) (i j l : Fin 3) :
    (maskedPhysical.eval (x.append (.cons (fun _ => d) .nil : Tuple Tensor [R0]))).get .here
      (Fin.cases i (pairCoord j l)) = d * (x.get .here (vecCoord (index (i,j,l)))).re := by
  rw [singleton_repr x]
  exact maskedPhysical_eval _ _ _ _ _

private theorem maskedMode_apply (x : Tuple Tensor [CVec 27]) (d : ℝ) (i j l : Fin 3) :
    (maskedMode.eval (x.append (.cons (fun _ => d) .nil : Tuple Tensor [R0]))).get .here
      (Fin.cases i (pairCoord j l)) = (d : ℂ) * x.get .here (vecCoord (index (i,j,l))) := by
  rw [singleton_repr x]
  exact maskedMode_eval _ _ _ _ _

private def meanInputs (c : Chart) (rs : List Member) (w : Tensor (Data c rs))
    (q : Tensor (Vec c.parameters)) (p : ℝ × ℝ) : Tuple Tensor (MeanInputs c rs) :=
  .cons w (.cons q (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil)))

private theorem meanHead_eval (c : Chart) (rs : List Member) (w : Tensor (Data c rs))
    (q : Tensor (Vec c.parameters)) (p : ℝ × ℝ) :
    (meanHead c rs).eval (meanInputs c rs w q p) =
      .cons w (.cons q (.cons (fun _ => 0) .nil)) := rfl

private theorem meanPlane_eval (c : Chart) (rs : List Member) (w : Tensor (Data c rs))
    (q : Tensor (Vec c.parameters)) (p : ℝ × ℝ) :
    (meanPlane c rs).eval (meanInputs c rs w q p) = FarField.planeInput w p := rfl

attribute [local irreducible] TensorMap.eval

theorem givenHessianMap_eval_of_reps (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space)
    (rep : RepresentativeHessians c rs w q)
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    (givenHessianMap c rs).eval (hessianInputs c rs w.val q σ y) =
      .cons (fun a => knotZeroHess P D σ y (unitVector (a 1)) (unitVector (a 2)) (a 0)) .nil := by
  intro P D
  rw [givenHessianMap, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, hessianMask_eval]
  apply output_eq
  intro i j l
  rw [maskedPhysical_apply]
  change _ = knotZeroHess P D σ y (unitVector j) (unitVector l) i
  by_cases h : KnotZero.planeOf y ∈
      mirrorKnots (movedShapeParams c rs w.val q) (givenJets c rs w.val).model
  · simp only [P, D, h, ite_true, zero_mul, knotZeroHess, KnotZero.zeroOn, zero_apply]
    rfl
  · simp only [P, D, h, ite_false, one_mul, knotZeroHess, KnotZero.zeroOn]
    rw [eval_all_of_reps c rs w q σ y i j l rep conj flip h]
    exact (shapeHess_component P D σ y _ _ _).symm

theorem hessianModeMap_eval_of_reps (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (ξ : Harmonic) (σ : ℝ) (y : Space)
    (rep : RepresentativeHessians c rs w q)
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (modes : ExactModes (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    (hessianModeMap c rs ξ).eval (hessianInputs c rs w.val q σ y) =
      .cons (FarFieldVort.modeTensor
        (modeSecondDeriv ξ (knotZeroHess (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) σ y)) .nil := by
  let P := movedShapeParams c rs w.val q
  let D := (givenJets c rs w.val).model
  rw [hessianModeMap, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, hessianMask_eval]
  apply output_eq
  intro i j l
  rw [maskedMode_apply]
  change _ = modeSecondDeriv ξ (knotZeroHess P D) σ y (i,j,l)
  rw [modes.hessian]
  by_cases h : KnotZero.planeOf y ∈
      mirrorKnots (movedShapeParams c rs w.val q) (givenJets c rs w.val).model
  · simp only [h, ite_true, Complex.ofReal_zero, zero_mul]
  · simp only [h, ite_false, Complex.ofReal_one, one_mul]
    exact eval_mode_of_reps c rs w q ξ σ y i j l rep conj flip h

theorem meanVorticityMap_eval_of_reps (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (p : ℝ × ℝ)
    (rep : RepresentativeHessians c rs w q)
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (modes : ExactModes (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (waves : HessianWaves (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    (meanVorticityMap c rs).eval (meanInputs c rs w.val q p) =
      .cons (fun a => labelGrad 19 (0,0) (vorticityGradOf (knotZeroHess P D)) p (a 0,a 1)) .nil := by
  intro P D
  rw [meanVorticityMap, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval,
    TensorMap.pipeMaps_eval, meanHead_eval, meanPlane_eval, FarField.planePointMap_eval]
  change FarFieldVort.curlMode.eval ((hessianModeMap c rs (0,0)).eval
    (hessianInputs c rs w.val q 0 (planePoint p))) = _
  rw [hessianModeMap_eval_of_reps c rs w q (0,0) 0 (planePoint p) rep conj flip modes,
    FarFieldVort.curlMode_eval]
  refine congrArg (fun t : Tensor (CMat 3 3) => (.cons t .nil : Tuple Tensor [CMat 3 3]))
    (funext fun a => ?_)
  apply (FarFieldVort.labelGrad_zero_vorticityGrad 19 (knotZeroHess P D) p ?_ (a 0) (a 1)).symm
  intro ijl
  simpa only [zero_add] using FourierReference.continuous_rotatedHess P D waves 0 (planePoint p) ijl

end
end AlpogeBuckmaster.Translation.ProfileField
