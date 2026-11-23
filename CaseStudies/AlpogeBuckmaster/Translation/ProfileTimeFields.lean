import Certificate.ProfileTimeFields
import Translation.ProfileTimeAffine
import Translation.GivenInstantiation

namespace AlpogeBuckmaster.Translation.ProfileTime
open NumericalCertificates RealNode ProfileField Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
noncomputable section

theorem referenceTime_eq (s : ShiftEnclosure.Layout) (w : (ShiftEnclosure.certificate s).witness)
    (agree : AgreesWithPaper (ShiftEnclosure.refC s) s.refMembers (ShiftEnclosure.referenceData s w.val))
    (q : Tensor (Vec s.chart.parameters)) (σ : ℝ) (y : Space) (i : Fin 3) :
    atPoint (referenceTime s) w.val q σ y i =
      timeDeriv (shapeInfoField (ShiftEnclosure.referenceParams s w.val)
        (ShiftEnclosure.referenceJets s w.val).model) σ y i := by
  let c := ShiftEnclosure.refC s
  let u := ShiftEnclosure.referenceWitness s w
  have base : movedShapeParams c s.refMembers u.val (fun _ => 0) =
      ShiftEnclosure.referenceParams s w.val := by
    simp [movedShapeParams, movedParams, phaseRate, ShiftEnclosure.referenceParams, c, u]
    rfl
  have slope := evaluate_eq_timeDeriv c s.refMembers u agree (fun _ => 0) σ y i
  change atPoint (evaluate c s.refMembers) u.val (fun _ => 0) σ y i =
    timeDeriv (shapeInfoField (movedShapeParams c s.refMembers u.val (fun _ => 0))
      (ShiftEnclosure.referenceJets s w.val).model) σ y i at slope
  rw [base] at slope
  unfold atPoint referenceTime
  rw [TensorMap.pipeMaps_eval]
  exact slope

theorem familyTime_eq (s : ShiftEnclosure.Layout) (w : (ShiftEnclosure.certificate s).witness)
    (centre : AgreesWithPaper (s.centre.chart s.chart) s.centre.members
      (centreData s.chart s.centre s.tangents (ShiftEnclosure.familyData s w.val)))
    (tangent : ∀ j : Fin s.tangents.length,
      AgreesWithPaper ((s.tangents.get j).chart s.chart) (s.tangents.get j).members
        (tangentData s.chart s.centre s.tangents (ShiftEnclosure.familyData s w.val) j))
    (q : Fin s.chart.parameters → ℝ) (σ : ℝ) (y : Space) (i : Fin 3) :
    atPoint (familyTime s) w.val (fun u => q (u 0)) σ y i =
      timeDeriv ((ShiftEnclosure.decodeProfile s w.val).field q) σ y i := by
  unfold atPoint familyTime
  rw [TensorMap.pipeMaps_eval]
  exact affine_eq_timeDeriv s.chart s.centre s.tangents s.arity (ShiftEnclosure.familyWitness s w)
    centre tangent q σ y i

end
end AlpogeBuckmaster.Translation.ProfileTime
