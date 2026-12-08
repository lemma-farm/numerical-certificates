import Translation.AssemblyRowFunctionalBudgets

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis Assembly CellCalculus
open AssemblyRows (WeakMargins StrictMargins)
noncomputable section
variable {D : CellLayerData k C nE nM}

/-- Pointwise residuals for the all-label physical charges. The existing
cell-calculus condition bounds these fields on resolved labels. -/
structure RegionChecks (D : CellLayerData k C nE nM) : Prop where
  strain : ∀ K ι, ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ (u : Space),
    WeakMargins (fun _ : Fin 1 => (D.charges (some K)).curl ι p * ‖u‖ ^ 2 -
      inner ℝ (strainOf D.given σ (cylPoint p.1 θ p.2) u) u)
  mean : ∀ K ι, ∀ p ∈ (D.mesh.box K).rect, ∀ u : Fin 3 → ℂ,
    WeakMargins (fun _ : Fin 1 => (D.charges (some K)).product ι p ^ 2 * (∑ b, ‖u b‖ ^ 2) -
      ∑ a : Fin 3, ‖∑ b : Fin 3, labelGrad D.azimuthOrder (0, 0) (vorticityGradOf D.givenHess) p (a, b) * u b‖ ^ 2)
  wave : ∀ K ι, ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ (u : Space),
    WeakMargins (fun _ : Fin 1 => (D.charges (some K)).gradient ι p * ‖u‖ -
      ‖vorticityGradOf D.givenHess σ (cylPoint p.1 θ p.2) u -
        CellMatField.frameMap θ (fun a b => (labelGrad D.azimuthOrder (0, 0) (vorticityGradOf D.givenHess) p (a, b)).re) u‖)
  length : ∀ K ι, ∀ p ∈ (D.mesh.box K).rect,
    StrictMargins (fun _ : Fin 1 => (D.charges (some K)).length ι p)
  common : ∀ K ι ι', ∀ p ∈ (D.mesh.box K).rect,
    WeakMargins (fun _ : Fin 1 => -((D.charges (some K)).length ι p - (D.charges (some K)).length ι' p) ^ 2)
  nonnegative : ∀ K ι, ∀ p ∈ (D.mesh.box K).rect,
    WeakMargins (![(D.charges (some K)).product ι p, (D.charges (some K)).gradient ι p] : Fin 2 → ℝ)

theorem RegionChecks.sound (h : RegionChecks D) (K : Fin D.mesh.count) :
    IsRegionChargeBound D.azimuthOrder (D.mesh.box K).rect D.given D.givenHess (D.charges (some K)) where
  strain := fun ι p hp σ θ u => sub_nonneg.mp ((h.strain K ι p hp σ θ u).nonneg 0)
  mean_gradient := fun ι p hp u => sub_nonneg.mp ((h.mean K ι p hp u).nonneg 0)
  wave_gradient := fun ι p hp σ θ u => sub_nonneg.mp ((h.wave K ι p hp σ θ u).nonneg 0)
  length_common := fun ι ι' p hp => by
    have check := (h.common K ι ι' p hp).nonneg 0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp check) (sq_nonneg _)))
  length_pos := fun ι p hp => (h.length K ι p hp).pos 0
  charges_nonneg := fun ι p hp => ⟨(h.nonnegative K ι p hp).nonneg 0, (h.nonnegative K ι p hp).nonneg 1⟩

theorem RegionChecks.cellSound (h : RegionChecks D) (K : Fin D.mesh.count) :
    IsChargeBound D.azimuthOrder (D.mesh.box K) (D.mesh.resolved K)
      D.given D.givenHess (D.charges (some K)) :=
  ⟨fun ι _ => (h.sound K).strain ι, fun ι _ => (h.sound K).mean_gradient ι,
    fun ι _ => (h.sound K).wave_gradient ι⟩

end
end AlpogeBuckmaster.Translation.AssemblyPotential
