import Translation.PairSurrogate
import Translation.PinFourierInterior

namespace AlpogeBuckmaster.Translation.PairSurrogate

open Breakdown Breakdown.CertCell AssemblyGamma
open Breakdown.CellCert.CellAnalysis MeasureTheory
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- The pin branch uses the exact closed-cell evaluator on the rectangle.
Outside the rectangle only source comparisons can read these values. -/
structure ClosedPinProfiles (P : Profiles D degree) (R : CellCalculus.CellCalculusEntry D) : Prop where
  on : ∀ K i ι, ∀ p ∈ (D.mesh.box K).rect, ∀ a b,
    R.pairProfile K (.inr i) ι p a b =
      PinFourier.cellCoefficient (D.pinValues i) D.mesh.box D.azimuthOrder ι p a b
  outside : ∀ K i ι p, p ∉ (D.mesh.box K).rect → ∀ a b,
    R.pairProfile K (.inr i) ι p a b = P.decode K (.inr i) ι p a b

theorem ClosedPinProfiles.pinExact {P : Profiles D degree} (h : ClosedPinProfiles P R)
    (inst : Instance.IsPinInstance D) : PinExact D R :=
  fun K i ι p hp a b => (h.on K i ι p hp a b).trans (PinFourier.gradAt_eq inst K i ι p hp a b).symm

def bulkPinPoly (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (i : Fin k)
    (ι : Label) (a b : Fin 3) : Poly :=
  if ι ∈ (D.pinValues i).labels K then
    reference (D.mesh.box K) ((D.pinValues i).comp K ι a b).coef
  else 0

/-- The bulk coefficients are tested independently of the closed-face
evaluation. Almost everywhere the other cell indicators contribute zero. -/
theorem ClosedPinProfiles.aeMatches {P : Profiles D degree} (h : ClosedPinProfiles P R)
    (act : ActuatorProfilesMatch P R) (inst : Instance.IsPinInstance D) (azimuth : 0 < D.azimuthOrder)
    (bulk : ∀ K i, ∀ ι ∈ P.labels, ∀ a b,
      P.poly K ι (.inr i) (a,b) = bulkPinPoly D K i ι a b) : P.AEMatches R := by
  refine ⟨act.labels, ?_⟩
  intro K ι hi g a b
  rcases g with i | i
  · exact Filter.Eventually.of_forall fun p => act.profiles K ι hi i p a b
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc :
        MeasurableSet (D.mesh.box K).rect),
      PinFourier.pinProfile_ae_polynomial inst azimuth.ne' K i ι a b] with p hp hbulk
    rw [h.on K i ι p hp a b]
    change P.decode K (.inr i) ι p a b = PinFourier.pinProfile D K i ι p a b
    change PinFourier.pinProfile D K i ι p a b =
      (if ι ∈ (D.pinValues i).labels K then ((D.pinValues i).comp K ι a b).eval (D.mesh.box K) p else 0) at hbulk
    rw [hbulk]
    unfold Profiles.decode
    rw [bulk K i ι hi a b]
    by_cases active : ι ∈ (D.pinValues i).labels K
    · simp [bulkPinPoly, active, reference_at, CellPoly.eval, AssemblyElimination.eval]
    · simp [bulkPinPoly, active]

/-- Only the source comparison over the selected band requires a closed-face
identity with the finite band polynomials. -/
theorem ClosedPinProfiles.exactBand {P : Profiles D degree} (h : ClosedPinProfiles P R)
    (act : ActuatorProfilesMatch P R)
    (check : ∀ K i, ∀ ι ∈ D.mesh.band K, ι ∈ P.labels → ∀ p ∈ (D.mesh.box K).rect, ∀ a b,
      P.decode K (.inr i) ι p a b =
        PinFourier.cellCoefficient (D.pinValues i) D.mesh.box D.azimuthOrder ι p a b) :
    P.ExactBand R := by
  intro K ι hb hi g p a b
  rcases g with i | i
  · exact act.profiles K ι hi i p a b
  · by_cases hp : p ∈ (D.mesh.box K).rect
    · exact (check K i ι hb hi p hp a b).trans (h.on K i ι p hp a b).symm
    · exact (h.outside K i ι p hp a b).symm

end
end AlpogeBuckmaster.Translation.PairSurrogate
