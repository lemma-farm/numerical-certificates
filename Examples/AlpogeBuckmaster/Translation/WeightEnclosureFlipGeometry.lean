import Translation.InstanceDataSymmetries
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance Breakdown.CertCell.ScalarShape
open Breakdown.CellCert.GivenFields (ChartParams chartT heightRatio)
open private axisRotation planeFlip axialRot_coords flipPoint_coords from Translation.InstanceDataSymmetries
noncomputable section

/-- Reflection exchanges the two half-plane tables, with the same knots,
decay, radial power and value at the origin. -/
def reflectedBound (b : ChartBound) : ChartBound := { b with data := b.data.mirror }

theorem chartBound_axisymmetric (b : ChartBound) (P : ChartParams) :
    IsAxisymmetric (b.eval P) := by
  intro φ y
  have norm : ‖axialRot φ y‖ = ‖y‖ := (axisRotation φ).norm_map y
  have zero : axialRot φ y = 0 ↔ y = 0 := by rw [← norm_eq_zero, norm, norm_eq_zero]
  have z := (axialRot_coords φ y).2.2
  simp only [ChartBound.eval, planeMinEval,StepDatum.upperValue,StepDatum.lowerValue,chartT,heightRatio,
    zero,norm,z]

/-- The paper takes the minimum of both traces on the equatorial plane. -/
theorem reflectedBound_flipPoint (b : ChartBound) (P : ChartParams) (y : Space) :
    (reflectedBound b).eval P (flipPoint y) = b.eval P y := by
  have norm : ‖flipPoint y‖ = ‖y‖ := (planeFlip).norm_map y
  have zero : flipPoint y = 0 ↔ y = 0 := by rw [← norm_eq_zero, norm, norm_eq_zero]
  have z := (flipPoint_coords y).2.2
  simp only [reflectedBound, ChartBound.eval, planeMinEval,StepDatum.mirror,StepDatum.upperValue,
    StepDatum.lowerValue,chartT,heightRatio,zero,norm,z,neg_div,neg_neg,neg_eq_zero,neg_pos]
  rcases lt_trichotomy (y 2) 0 with h | h | h
  · simp [h,h.ne,h.not_gt]
  · simp [h,min_comm]
  · simp [h,h.ne',h.not_gt]

/-- Harmonic reflection acts on the table lookup. The spatial identities then
hold at every point, including the origin and the plane between the tables. -/
theorem valuesFlip_of_tables (V : BoundValues) (m : PieceWeights C nE nM)
    (amp : ∀ β, V.ampW (flipLabel β) = reflectedBound (V.ampW β) ∧
      V.ampGradW (flipLabel β) = reflectedBound (V.ampGradW β) ∧
      V.ampVort (flipLabel β) = reflectedBound (V.ampVort β) ∧
      V.ampGradVort (flipLabel β) = reflectedBound (V.ampGradVort β))
    (supV : V.supVort = reflectedBound V.supVort)
    (supG : V.supGradVort = reflectedBound V.supGradVort)
    (eps : ∀ i, IsAxisymmetric (m.epsP i).speed)
    (mu : ∀ i, IsAxisymmetric (m.muP i).speed) :
    InstanceSplit.ValuesFlipClauses m V.bounds := by
  refine ⟨?_,?_,?_,?_,eps,mu⟩
  · intro β y
    obtain ⟨w,g,v,h⟩ := amp β
    simp only [BoundValues.bounds,w,g,v,h,reflectedBound_flipPoint,and_self]
  · intro y
    have eq_flip (b : ChartBound) (equal : b = reflectedBound b) : b.eval V.chart (flipPoint y) = b.eval V.chart y := by
      conv_lhs => rw [equal]
      exact reflectedBound_flipPoint b _ y
    exact ⟨eq_flip _ supV,eq_flip _ supG⟩
  · intro β φ y
    exact ⟨chartBound_axisymmetric _ _ φ y,chartBound_axisymmetric _ _ φ y,
      chartBound_axisymmetric _ _ φ y,chartBound_axisymmetric _ _ φ y⟩
  · intro φ y
    exact ⟨chartBound_axisymmetric _ _ φ y,chartBound_axisymmetric _ _ φ y⟩

end
end AlpogeBuckmaster.Translation.WeightEnclosure
