import Auxiliary.CellModelSplitQueries
import Auxiliary.CellModelSplitZero
import Translation.InstanceDataModel

namespace AlpogeBuckmaster.Translation.CellModelSplit
open NumericalCertificates Breakdown Breakdown.CertCell CellCalculus MeasureTheory
open Breakdown.CellCert.CellAnalysis (cylPoint)
noncomputable section

def ErrorSigns (e : ModelErrors) : Prop :=
  0 ≤ e.velocity ∧ 0 ≤ e.vorticity ∧ 0 ≤ e.strain ∧ 0 ≤ e.vorticityGrad ∧
    0 ≤ e.velocityHigh ∧ 0 ≤ e.vorticityHigh ∧ 0 ≤ e.strainHigh ∧ 0 ≤ e.vorticityGradHigh

def velocityAt (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (σ : ℝ) (y : Space)
    (ε : ℝ) :=
  vectorError.eval (vectorInputs (D.given σ y)
    (D.model.velocity.field D.mesh.box D.azimuthOrder σ y) (D.modelErrors K).velocity ε)

def vorticityAt (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (σ : ℝ) (y : Space)
    (ε : ℝ) :=
  vorticityError.eval (vorticityInputs (fderiv ℝ (D.given σ) y)
    (D.model.vorticity.field D.mesh.box D.azimuthOrder σ y) (D.modelErrors K).vorticity ε)

def strainAt (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (σ : ℝ) (y u : Space)
    (ε : ℝ) :=
  strainError.eval (strainInputs (fderiv ℝ (D.given σ) y)
    (D.model.strain.field D.mesh.box D.azimuthOrder σ y) u (D.modelErrors K).strain ε)

def vortGradientAt (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (σ : ℝ) (y u : Space)
    (ε : ℝ) :=
  vortGradientError.eval (vortGradientInputs (D.givenHess σ y)
    (D.model.vorticityGrad.field D.mesh.box D.azimuthOrder σ y) u (D.modelErrors K).vorticityGrad ε)

/-- Check the full remainder on the paper's own cell. The direction inputs
range over all real vectors. The Hessian tests keep the full plane-a.e.
quantifier with every time and angle inside that quantifier. -/
structure Checks (D : CellLayerData k C nE nM) : Prop where
  velocity : ∀ K σ y, y ∈ ownSolid D.mesh.box K → ∀ ε > 0,
    allPositive [[]] (velocityAt D K σ y ε)
  vorticity : ∀ K σ y, y ∈ ownSolid D.mesh.box K → ∀ ε > 0,
    allPositive [[]] (vorticityAt D K σ y ε)
  strain : ∀ K σ y, y ∈ ownSolid D.mesh.box K → ∀ u ε, 0 < ε →
    allPositive [[]] (strainAt D K σ y u ε)
  vortGradient : ∀ K, ∀ᵐ p : ℝ × ℝ, ∀ σ θ : ℝ, cylPoint p.1 θ p.2 ∈ ownSolid D.mesh.box K →
    ∀ u ε, 0 < ε → allPositive [[]] (vortGradientAt D K σ (cylPoint p.1 θ p.2) u ε)

/-- Passing physical residual tests and algebraic model certificates give the
paper's complete split with zero high and long tails. The prescribed cut
remains available to downstream estimates. -/
theorem of_checks (D : CellLayerData k C nE nM) (cut : Fin D.mesh.count → ℕ)
    (model : InstanceModel.ModelFacts D) (signs : ∀ K, ErrorSigns (D.modelErrors K))
    (checks : Checks D) :
    ∀ K, IsCellModelSplit D.mesh.box D.azimuthOrder K (D.mesh.maxVolumeDeg K) D.given D.givenHess
      D.model (D.modelErrors K) zeroHigh (zeroLong (cut K)) := by
  intro K
  have nn := signs K
  refine of_zero_tails D.mesh.box D.azimuthOrder K (D.mesh.maxVolumeDeg K) (cut K)
    D.given D.givenHess D.model (D.modelErrors K) ?_ ?_ ?_ ?_ model.conjugate_closed nn
  · intro σ y hy
    exact (vectorError_iff _ _ _).1 (checks.velocity K σ y hy)
  · intro σ y hy
    apply (vectorError_iff _ _ _).1
    intro ε hε
    have h := checks.vorticity K σ y hy ε hε
    rwa [vorticityAt, vorticityError_eval] at h
  · intro σ y hy
    apply (linearError_iff _ _ _ nn.2.2.1).1
    intro u ε hε
    have h := checks.strain K σ y hy u ε hε
    rwa [strainAt, strainError_eval] at h
  · filter_upwards [checks.vortGradient K] with p hp σ θ hy
    apply (linearError_iff _ _ _ nn.2.2.2.1).1
    intro u ε hε
    have h := hp σ θ hy u ε hε
    rwa [vortGradientAt, vortGradientError_eval] at h

/-- The model closure and signs are read from the same finite model table and
its certificate. All analytic tests use that very decoder. -/
theorem of_model_witness (s : InstanceModel.Layout n) (w : (InstanceModel.certificate s).witness)
    (D : CellLayerData k C nE nM) (count : D.mesh.count = n) (cut : Fin D.mesh.count → ℕ)
    (checks : Checks (InstanceModel.withModel s w.val D count)) :
    let d := InstanceModel.withModel s w.val D count
    ∀ K, IsCellModelSplit d.mesh.box d.azimuthOrder K (d.mesh.maxVolumeDeg K) d.given d.givenHess
      d.model (d.modelErrors K) zeroHigh (zeroLong (cut K)) := by
  intro d
  exact of_checks d cut (InstanceModel.model_facts s w.val D count)
    (fun K => by
      obtain ⟨a,b,c,e,f,g,h,i,_⟩ := InstanceModel.errors_nonneg s w D count K
      exact ⟨a,b,c,e,f,g,h,i⟩) checks

/-- With the shared reference as the given field, the first check can directly
consume the finite evaluator for the ordinary reference coefficients. -/
theorem velocity_of_reference (s : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data s))
    (D : CellLayerData k C nE nM) (given : D.given = ShiftEnclosure.referenceAt s w)
    (pass : ∀ K σ y, y ∈ ownSolid D.mesh.box K → ∀ ε > 0,
      allPositive [[]] ((referenceVelocityError s).eval (referenceInputs s w σ y
        (D.model.velocity.field D.mesh.box D.azimuthOrder σ y) (D.modelErrors K).velocity ε))) :
    ∀ K σ y, y ∈ ownSolid D.mesh.box K → ∀ ε > 0,
      allPositive [[]] (velocityAt D K σ y ε) := by
  intro K σ y hy ε hε
  have h := pass K σ y hy ε hε
  rw [referenceVelocityError_eval] at h
  simpa only [velocityAt, given] using h

end
end AlpogeBuckmaster.Translation.CellModelSplit
