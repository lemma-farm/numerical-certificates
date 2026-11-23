import Translation.CellModelSplit
import Certificate.InstanceDataModelEval
import Auxiliary.CellModelSplitDomain
import Auxiliary.CellModelSplitKnots

namespace AlpogeBuckmaster.Translation.CellModelSplit
open NumericalCertificates Breakdown Breakdown.CertCell CellCalculus MeasureTheory DefectFields
open Breakdown.CellCert.CellAnalysis (cylPoint)
open Breakdown.CertCell.GivenShape (ShapeParams TimeFieldData knotZeroHess shapeHess)
open ShiftEnclosure (vectorTensor)
noncomputable section

/-- The four polynomial model fields use one cell, time and Cartesian point. -/
def modelEval (s : InstanceModel.Layout n) (w : Tensor (InstanceModel.Data s))
    (walls : Tensor (CellMesh.Data n)) (K : Fin n) (m : ℕ) (σ : ℝ) (y : Space) :=
  (InstanceModel.cellEvaluate s K m).eval
    (.cons w (.cons walls (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))

def modelValues (D : CellLayerData k C nE nM) (σ : ℝ) (y : Space) :
    Tuple Tensor [V3,V3,J3,J3] :=
  .cons (vectorTensor (D.model.velocity.field D.mesh.box D.azimuthOrder σ y))
    (.cons (vectorTensor (D.model.vorticity.field D.mesh.box D.azimuthOrder σ y))
      (.cons (coordinateMatrix (D.model.strain.field D.mesh.box D.azimuthOrder σ y))
        (.cons (coordinateMatrix (D.model.vorticityGrad.field D.mesh.box D.azimuthOrder σ y)) .nil)))

/-- Exact physical Jacobian coordinates at all points of each own solid. -/
def FirstJetMatches (D : CellLayerData k C nE nM) (J : ℝ → Space → Tensor J3) : Prop :=
  ∀ K σ y, y ∈ ownSolid D.mesh.box K → J σ y = coordinateMatrix (fderiv ℝ (D.given σ) y)

/-- Exact coordinates of the masked physical Hessian at almost every plane
point, with all times and angles quantified inside the exceptional set. -/
def SecondJetMatches (D : CellLayerData k C nE nM) (H : ℝ → Space → Tensor H3) : Prop :=
  ∀ K, ∀ᵐ p : ℝ × ℝ, ∀ σ θ : ℝ, cylPoint p.1 θ p.2 ∈ ownSolid D.mesh.box K →
    let y := cylPoint p.1 θ p.2
    H σ y = FarFieldVort.hessianTensor (hessian (D.givenHess σ y))

/-- Exact unmasked Hessian coordinates suffice because the removed knots
form a null set in the paper's integration plane. -/
theorem secondJet_of_shapeHess (D : CellLayerData k C nE nM) (P : ShapeParams)
    (A : TimeFieldData) (H : ℝ → Space → Tensor H3) (installed : D.givenHess = knotZeroHess P A)
    (agreement : ∀ K, ∀ᵐ p : ℝ × ℝ, ∀ σ θ : ℝ, cylPoint p.1 θ p.2 ∈ ownSolid D.mesh.box K →
      let y := cylPoint p.1 θ p.2
      H σ y = FarFieldVort.hessianTensor (hessian (shapeHess P A σ y))) :
    SecondJetMatches D H := by
  intro K
  filter_upwards [agreement K, ae_cylPoint_knotZeroHess_eq P A] with p hp hm σ θ hy
  dsimp only
  rw [installed, hm σ θ]
  exact hp σ θ hy

/-- The actual polynomial model table is evaluated at each physical query.
The reference supplies the velocity. The Jacobian and masked Hessian can
come from a separate exact reference jet evaluator. -/
structure EvaluatedChecks (D : CellLayerData k C nE nM)
    (s : InstanceModel.Layout D.mesh.count) (w : Tensor (InstanceModel.Data s))
    (walls : Tensor (CellMesh.Data D.mesh.count))
    (t : ShiftEnclosure.Layout) (ref : Tensor (ShiftEnclosure.Data t))
    (J : ℝ → Space → Tensor J3) (H : ℝ → Space → Tensor H3) : Prop where
  velocity : ∀ K σ y, y ∈ ownSolid D.mesh.box K → ∀ ε > 0,
    let m := modelEval s w walls K D.azimuthOrder σ y
    allPositive [[]] ((referenceVelocityError t).eval
      (.cons ref (.cons (fun _ => σ) (.cons (vectorTensor y) (.cons (m.get .here)
        (.cons (fun _ => (D.modelErrors K).velocity) (.cons (fun _ => ε) .nil)))))))
  vorticity : ∀ K σ y, y ∈ ownSolid D.mesh.box K → ∀ ε > 0,
    let m := modelEval s w walls K D.azimuthOrder σ y
    allPositive [[]] (vorticityError.eval (.cons (J σ y) (.cons (m.get (.next .here))
      (.cons (fun _ => (D.modelErrors K).vorticity) (.cons (fun _ => ε) .nil)))))
  strain : ∀ K σ y, y ∈ ownSolid D.mesh.box K → ∀ u ε, 0 < ε →
    let m := modelEval s w walls K D.azimuthOrder σ y
    allPositive [[]] (strainError.eval (.cons (J σ y) (.cons (m.get (.next (.next .here)))
      (.cons (vectorTensor u) (.cons (fun _ => (D.modelErrors K).strain) (.cons (fun _ => ε) .nil))))))
  vortGradient : ∀ K, ∀ᵐ p : ℝ × ℝ, ∀ σ θ : ℝ, cylPoint p.1 θ p.2 ∈ ownSolid D.mesh.box K →
    ∀ u ε, 0 < ε →
      let y := cylPoint p.1 θ p.2
      let m := modelEval s w walls K D.azimuthOrder σ y
      allPositive [[]] (vortGradientError.eval (.cons (H σ y) (.cons (m.get (.next (.next (.next .here))))
        (.cons (vectorTensor u) (.cons (fun _ => (D.modelErrors K).vorticityGrad) (.cons (fun _ => ε) .nil))))))

attribute [local irreducible] modelEval referenceVelocityError vorticityError strainError vortGradientError

theorem checks_of_model_eval (D : CellLayerData k C nE nM)
    (s : InstanceModel.Layout D.mesh.count) (w : Tensor (InstanceModel.Data s))
    (walls : Tensor (CellMesh.Data D.mesh.count))
    (t : ShiftEnclosure.Layout) (ref : Tensor (ShiftEnclosure.Data t))
    (J : ℝ → Space → Tensor J3) (H : ℝ → Space → Tensor H3)
    (given : D.given = ShiftEnclosure.referenceAt t ref)
    (model : ∀ K σ y, y ∈ ownSolid D.mesh.box K →
      modelEval s w walls K D.azimuthOrder σ y = modelValues D σ y)
    (first : FirstJetMatches D J) (second : SecondJetMatches D H)
    (pass : EvaluatedChecks D s w walls t ref J H) : Checks D := by
  refine ⟨velocity_of_reference t ref D given ?_, ?_, ?_, ?_⟩
  · intro K σ y hy ε hε
    have h := pass.velocity K σ y hy ε hε
    rw [model K σ y hy] at h
    exact h
  · intro K σ y hy ε hε
    have h := pass.vorticity K σ y hy ε hε
    rw [model K σ y hy, first K σ y hy] at h
    exact h
  · intro K σ y hy u ε hε
    have h := pass.strain K σ y hy u ε hε
    rw [model K σ y hy, first K σ y hy] at h
    exact h
  · intro K
    filter_upwards [pass.vortGradient K, second K] with p hp hsecond σ θ hy u ε hε
    let y := cylPoint p.1 θ p.2
    have h := hp σ θ hy u ε hε
    dsimp only at h
    have jet : H σ y = FarFieldVort.hessianTensor (hessian (D.givenHess σ y)) :=
      hsecond σ θ hy
    rw [model K σ y hy, jet] at h
    exact h

end
end AlpogeBuckmaster.Translation.CellModelSplit
