import Translation.ProfileJacobian
import Translation.ProfileHessianMembers

namespace AlpogeBuckmaster.Translation.ProfileField

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open FourierReference VelocityHessian MeasureTheory
open VelocityProduct (Jet)
open private singleton_repr from Translation.OrbitEvaluationTensor

noncomputable section

theorem representativeJacobians (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) : RepresentativeJacobians c rs w q := by
  intro pre r post heq σ y i j hn
  subst rs
  change ((jacobianRepresentative c r).eval (memberInputs c r
    (memberData c pre r post w.val) q σ y)).get .here (vecCoord (jacobianIndex (i,j))) = _
  rw [jacobianRepresentative_eval]
  exact congrArg Jet.firstV ((memberDirectionJet_eval c pre r post w q σ y
    (unitVector j) (unitVector j) hn).2 i)

private theorem memberKeys_differentiableAt (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space)
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (hn : KnotZero.planeOf y ∉ mirrorKnots (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ∀ k ∈ D.keys, DifferentiableAt ℝ (keyVector P k (D.amp k) σ) y := by
  let P := movedShapeParams c rs w.val q
  let J := givenJets c rs w.val
  refine differentiableKeys_of_representatives P J σ conj flip ?_ y hn
  intro k hk x hx
  have repr : k ∈ (rs.map Member.paperKey).toFinset := (givenJets_keys c rs w.val) ▸ hk
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp repr)
  obtain ⟨pre,post,e⟩ := List.append_of_mem hr
  subst rs
  exact (memberDirectionJet_eval c pre r post w q σ x 0 0 hx).1.differentiableAt (by norm_num)

/-- The same regular points used for the finite Jacobian are points of
differentiability of the actual decoded profile. -/
theorem differentiableAt_shapeInfoField_of_members (c : Chart) (rs : List Member)
    (w : (certificate c rs).witness) (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space)
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (hn : KnotZero.planeOf y ∉ mirrorKnots (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    DifferentiableAt ℝ (shapeInfoField P D σ) y := by
  intro P D
  exact realPartVec.differentiableAt.comp y
    (DifferentiableAt.fun_sum (memberKeys_differentiableAt c rs w q σ y conj flip hn))

/-- The Jacobian emitted by the packed profile is its actual Cartesian
derivative at every point outside the common mirror knots. -/
theorem givenJacobianMap_eval (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space)
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (hn : KnotZero.planeOf y ∉ mirrorKnots (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (i j : Fin 3) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ((givenJacobianMap c rs).eval (hessianInputs c rs w.val q σ y)).get .here (pairCoord i j) =
      fderiv ℝ (shapeInfoField P D σ) y (unitVector j) i := by
  exact givenJacobianMap_eval_of_reps c rs w q σ y (representativeJacobians c rs w q) conj flip hn
    (memberKeys_differentiableAt c rs w q σ y conj flip hn) i j

/-- The common set of good points works for every time and every Cartesian
Jacobian entry. -/
theorem givenJacobianMap_ae_tensor (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters))
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ∀ᵐ y : Space ∂volume, ∀ σ : ℝ,
      (givenJacobianMap c rs).eval (hessianInputs c rs w.val q σ y) =
        .cons (fun a => fderiv ℝ (shapeInfoField P D σ) y (unitVector (a 1)) (a 0)) .nil := by
  intro P D
  filter_upwards [VelocityChart.ae_awayFromMirrorKnots P D] with y hy σ
  let output := (givenJacobianMap c rs).eval (hessianInputs c rs w.val q σ y)
  change output = _
  rw [singleton_repr output]
  apply congrArg (fun t : Tensor DefectFields.J3 => (.cons t .nil : Tuple Tensor [DefectFields.J3]))
  funext a
  have eq := givenJacobianMap_eval c rs w q σ y conj flip hy (a 0) (a 1)
  have eta : pairCoord (a 0) (a 1) = a := by
    funext k
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun k => Fin.elim0 k) k) k
  rw [eta] at eq
  exact eq

theorem givenJacobianMap_ae (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters))
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ∀ᵐ y : Space ∂volume, ∀ (σ : ℝ) (i j : Fin 3),
      ((givenJacobianMap c rs).eval (hessianInputs c rs w.val q σ y)).get .here (pairCoord i j) =
        fderiv ℝ (shapeInfoField P D σ) y (unitVector j) i := by
  intro P D
  filter_upwards [givenJacobianMap_ae_tensor c rs w q conj flip] with y h σ i j
  exact congrArg (fun t : Tuple Tensor [DefectFields.J3] => t.get .here (pairCoord i j)) (h σ)

end
end AlpogeBuckmaster.Translation.ProfileField
