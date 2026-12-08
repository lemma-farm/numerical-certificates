import Translation.AdjointDefectPotentialFlux
import Translation.AdjointDefectPotential

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect MeasureTheory Filter
open ShiftEnclosure (vectorTensor)
open PotentialEvaluation (fluxField fluxField_eval fluxMap_joint_ae_differentiable)
open private forgetParameter from Translation.AdjointDefectPotential

noncomputable section

set_option maxHeartbeats 1500000

private def fluxQuery (s : PotentialEntry.Layout P n k) (j : Fin k) :
    TensorMap [P,Vec k,R0,Vec 3] [Mat 3 3] :=
  (forgetParameter P k).pipeMaps (centreFluxField s j)

def fluxEnergyLayout (s : PotentialEntry.Layout P n k) (j : Fin k)
    (layout : EnergyLayout P shells k) : EnergyLayout P shells k :=
  layout.withDensity ((fluxQuery s j).pipeMaps matrixDensity)

private def matrixEnergy
    (layout : EnergyLayout P shells k)
    (f : TensorMap [P,Vec k,R0,Vec 3] [Mat 3 3])
    (v : (energyCertificate (layout.withDensity (f.pipeMaps matrixDensity))).witness)
    (A : ℝ → Space → Space →L[ℝ] Space)
    (eq : ∀ q σ y, f.eval (sampleArgs v.val q σ y) = .cons (matrixTensor (A σ y)) .nil)
    (origin : vectorEntry (read layout.knots v.val) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots v.val) i <
      vectorEntry (read layout.knots v.val) (i+1)) :
    EnergyChecks v.val shells (Set.univ : Set (Fin k → ℝ)) (fun _ σ y => matSq (A σ y))
      (cap layout v.val) := by
  refine ⟨layout.withDensity (f.pipeMaps matrixDensity), v.property, origin, ordered, rfl, ?_⟩
  intro q _ σ _ y
  exact (matrix_sample_eq layout f v.val q σ y (A σ y) (eq q σ y)).symm.le

attribute [local irreducible] centreFluxField PotentialEntry.decode
  Breakdown.PotentialShape.PotentialSeries.toPotentialData matrixDensity

private theorem fluxQuery_eval (s : PotentialEntry.Layout P n k)
    (w : (PotentialEntry.certificate s).witness) (azimuth : ℕ) (j : Fin k) (hj : j ∈ s.active)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) :
    let e := PotentialEntry.decode s w.val azimuth
    (fluxQuery s j).eval (sampleArgs w.val q σ y) =
      .cons (matrixTensor (((e.series j).toPotentialData (e.params j)).flux σ y)) .nil := by
  intro e
  have input : (forgetParameter P k).eval (sampleArgs w.val q σ y) = fieldPoint w.val σ y := rfl
  calc
    _ = (centreFluxField s j).eval ((forgetParameter P k).eval (sampleArgs w.val q σ y)) :=
      TensorMap.pipeMaps_eval _ _ _
    _ = _ := (congrArg (centreFluxField s j).eval input).trans (centreFluxField_eval s w azimuth j hj σ y)

/-- The potential's third energy uses the same all-point flux sampler as
the centre remainder's finite differences. -/
def fluxEnergy (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (azimuth : ℕ) (j : Fin k) (hj : j ∈ s.active) (layout : EnergyLayout P shells k)
    (v : (energyCertificate (fluxEnergyLayout s j layout)).witness) (same : v.val = w.val)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w.val) i <
      vectorEntry (read layout.knots w.val) (i+1)) :
    let e := PotentialEntry.decode s w.val azimuth
    EnergyChecks w.val shells (Set.univ : Set (Fin k → ℝ)) (fun _ σ y =>
      matSq (((e.series j).toPotentialData (e.params j)).flux σ y)) (cap layout w.val) := by
  intro e
  let A := ((e.series j).toPotentialData (e.params j)).flux
  have hpass : ∀ xs, (energyCertificate (fluxEnergyLayout s j layout)).premise.Mem w.val xs →
      (energyCertificate (fluxEnergyLayout s j layout)).conclusion.Mem w.val xs := by
    rw [← same]
    exact v.property
  let r : (energyCertificate (fluxEnergyLayout s j layout)).witness := ⟨w.val,hpass⟩
  exact matrixEnergy layout (fluxQuery s j) r A (fluxQuery_eval s w azimuth j hj) origin ordered

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
