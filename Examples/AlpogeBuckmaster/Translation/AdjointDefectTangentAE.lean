import Translation.AdjointDefectTangent
import Translation.ProfileJacobianMembers

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation ProfileField FourierReference VelocityHessian MeasureTheory
open private movedTangent_shape from Translation.AdjointDefectTangent
noncomputable section

/-- The decoded moving tangent is differentiable on a common set of spatial
points of full volume for all time, using the same Fourier identities as its
pointwise evaluator. -/
theorem movedTangent_ae_differentiable (c : Chart) (f : FieldSpec) (fs : List FieldSpec)
    (arity : fs.length = c.parameters) (v : (affineCertificate c f fs arity).witness)
    (j : Fin fs.length) (q : Fin c.parameters → ℝ)
    (conj : ConjugateKeys (movedShapeParams ((fs.get j).chart c) (fs.get j).members
      (tangentData c f fs v.val j) (fun u => q (u 0)))
      (givenJets ((fs.get j).chart c) (fs.get j).members (tangentData c f fs v.val j)).model)
    (flip : FlipKeys (movedShapeParams ((fs.get j).chart c) (fs.get j).members
      (tangentData c f fs v.val j) (fun u => q (u 0)))
      (givenJets ((fs.get j).chart c) (fs.get j).members (tangentData c f fs v.val j)).model) :
    ∀ᵐ y : Space ∂volume, ∀ σ, DifferentiableAt ℝ
      (profileTangentAt (decodeAffine c f fs arity v.val) q (j.cast arity) σ) y := by
  let g := fs.get j
  let T := tangentWitness c f fs arity v j
  let Q : Tensor (Vec c.parameters) := fun u => q (u 0)
  let P := movedShapeParams (g.chart c) g.members T.val Q
  let D := (givenJets (g.chart c) g.members T.val).model
  obtain ⟨shape, jet⟩ := movedTangent_shape c f fs arity v.val j q
  filter_upwards [VelocityChart.ae_awayFromMirrorKnots P D] with y hy σ
  have h : DifferentiableAt ℝ (shapeInfoField P D σ) y :=
    differentiableAt_shapeInfoField_of_members (g.chart c) g.members T Q σ y conj flip hy
  change P = _ at shape
  change D = _ at jet
  rw [shape, jet] at h
  exact h

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
