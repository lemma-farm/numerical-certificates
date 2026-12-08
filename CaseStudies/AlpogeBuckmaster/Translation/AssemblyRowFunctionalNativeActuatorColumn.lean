import Translation.AssemblyRowFunctionalNativeQuadrature
import Translation.AssemblyRowFunctionalNativeTestView
import Translation.AssemblyActuatorModelData

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus NativeBand
noncomputable section

variable {P : TensorTy} (m : ActuatorModelLayout P n k)
  (K : Fin n) (label : ℤ × ℤ) (l : Fin k)

private abbrev actuatorViewDegree (a : Fin 3) : ℕ :=
  modelViewDegree (m.layouts l) K .velocity label a.val

/-- Project the velocity polynomial from the actual actuator model tensor.
A missing harmonic has the decoder's exact zero polynomial. -/
def actuatorView (a : Fin 3) : Coefficients P (actuatorViewDegree m K label l a) :=
  modelView (m.layouts l) (m.coefficients l) K .velocity label a.val

theorem actuatorView_at (w : Tensor P) (a : Fin 3) :
    cellPolyFromMatrix (actuatorViewDegree m K label l a) (read (actuatorView m K label l a) w) =
      if label ∈ (m.decode w l).labels K then (m.decode w l).comp K label a else CellPoly.zero := by
  rw [actuatorView, modelView_at]
  change _ = if label ∈ InstanceModel.labels (m.layouts l) K .velocity then _ else _
  split_ifs with h
  · rfl
  · exact InstanceModel.polynomial_off_labels _ _ _ _ _ h _

variable {D : CellLayerData k C e nM}

theorem actuatorColumnView_packed_at
    (K' : Fin D.mesh.count) (degree : ℕ) (w : Tensor P) (test : Fin 3 → Coefficients P degree)
    (p : Fin 3 → CellPoly) (walls : Fin 4 → Values P R0)
    (hl : (D.actuatorValues l).labels K' = (m.decode w l).labels K)
    (hc : ∀ a, (D.actuatorValues l).comp K' label a = (m.decode w l).comp K label a)
    (ht : ∀ a, cellPolyFromMatrix degree (read (test a) w) = p a)
    (h₁ : read (walls 0) w = fun _ => (D.mesh.box K').r₁)
    (h₂ : read (walls 1) w = fun _ => (D.mesh.box K').r₂)
    (h₃ : read (walls 2) w = fun _ => (D.mesh.box K').z₁)
    (h₄ : read (walls 3) w = fun _ => (D.mesh.box K').z₂) :
    rowComplexAt (actuatorColumnView (actuatorView m K label l) test walls) w =
      finiteActuatorRow D K' label p l := by
  apply actuatorColumnView_at K' label l p _ test walls w _ ht h₁ h₂ h₃ h₄
  intro a
  rw [actuatorView_at, actuatorModelPoly, hl, hc]

end
end AlpogeBuckmaster.Translation.AssemblyRows
