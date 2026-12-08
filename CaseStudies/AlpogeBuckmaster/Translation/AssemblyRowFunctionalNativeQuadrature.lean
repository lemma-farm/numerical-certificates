import Translation.AssemblyRowFunctionalNativePair
import Translation.AssemblyRowFunctionalNativeOwnScalar
import Translation.AssemblyRowActuatorQuadrature

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus Breakdown.CellCert.CellAnalysis
noncomputable section

variable {P : TensorTy} {d : Fin 3 → ℕ} {e : ℕ}

def actuatorColumnView (actuator : (c : Fin 3) → Values P (CMat (d c+1) (d c+1)))
    (test : Fin 3 → Values P (CMat (e+1) (e+1))) (walls : Fin 4 → Values P R0) : RowComplexMap P :=
  rowFiniteSum (List.ofFn fun c =>
    rowPairView (actuator c) (test c) (walls 0) (walls 1) (walls 2) (walls 3))

theorem actuatorColumnView_at {D : CellLayerData k C nE nM}
    (K : Fin D.mesh.count) (label : ℤ × ℤ) (l : Fin k)
    (p : Fin 3 → CellPoly) (actuator : (c : Fin 3) → Values P (CMat (d c+1) (d c+1)))
    (test : Fin 3 → Values P (CMat (e+1) (e+1))) (walls : Fin 4 → Values P R0)
    (w : Tensor P)
    (ha : ∀ c, cellPolyFromMatrix (d c) (read (actuator c) w) = actuatorModelPoly D K label l c)
    (ht : ∀ c, cellPolyFromMatrix e (read (test c) w) = p c)
    (h₁ : read (walls 0) w = fun _ => (D.mesh.box K).r₁)
    (h₂ : read (walls 1) w = fun _ => (D.mesh.box K).r₂)
    (h₃ : read (walls 2) w = fun _ => (D.mesh.box K).z₁)
    (h₄ : read (walls 3) w = fun _ => (D.mesh.box K).z₂) :
    rowComplexAt (actuatorColumnView actuator test walls) w = finiteActuatorRow D K label p l := by
  simp only [actuatorColumnView, rowFiniteSum_eval, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    finiteActuatorRow]
  apply Finset.sum_congr rfl
  intro c _
  unfold rowComplexAt
  rw [rowPairView_at _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄, ha, ht]

end
end AlpogeBuckmaster.Translation.AssemblyRows
