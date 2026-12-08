import Translation.TreeRowConditionsFlux
import Translation.TreeRowReasonPartMetadata
import Translation.TreeRowReasonEvaluation

namespace AlpogeBuckmaster.Translation.TreeRowConditions
open Breakdown.CertCell CellCalculus Assembly TreeRowReason
open Breakdown.CellCert.CellCoordinates (keyOf)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}
variable {s : TreeCandidate.Layout R} {d : TreeCandidate.Tables s}

/-- Validate the signs and endpoint addresses using the same gauge and key
dictionary as the decoded tree. -/
theorem fluxChecks_of_metadata (W : RowEntry D R (TreeCandidate.decode s d)) (K : Fin D.mesh.count)
    (a : CellVar D.mesh K (R.layouts K)) (w : FluxChoice (TreeCandidate.decode s d))
    (n : ((R.layouts K).layout a.1.1).modes) (face : Fin ((R.layouts K).layout a.1.1).segCount)
    (frequency : (n : ℤ) = 0)
    (eval : EvaluationChecks (if w.evaluation.conj then .conjugate else .direct) a.1.1
      (keyOf ((R.layouts K).layout a.1.1) a.2) w.evaluation)
    (parts : ∀ e : Fin 2,
      PartAtKey s d w.evaluation.label (.stream (streamEnds (((R.layouts K).layout a.1.1).segment face) e))
        false (w.endRe e) ∧
      PartAtKey s d w.evaluation.label (.stream (streamEnds (((R.layouts K).layout a.1.1).segment face) e))
        true (w.endIm e))
    (side : FluxSideChecks W K a n face w) :
    FluxChecks W K a w := by
  obtain ⟨sign,label⟩ := eval.directOrConjugate
  exact ⟨label,sign,n,face,frequency,fun e => ⟨(parts e).1.partBound,(parts e).2.partBound⟩,side⟩

end
end AlpogeBuckmaster.Translation.TreeRowConditions
