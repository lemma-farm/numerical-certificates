import Auxiliary.TreeRowReasonNormalRanks
import Translation.TreeRowReasonNormalIndices

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellFormula

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable {K : Fin D.mesh.count} {d : CellVar D.mesh K (R.layouts K)}

private def activeTag (reason : RowReason T K d) : ℤ :=
  match reason with
  | .unused => 0
  | _ => 1

private theorem activeTag_pos (reason : RowReason T K d) : 0 < activeTag reason ↔ ¬ reason.IsUnused := by
  cases reason <;> simp [activeTag, RowReason.IsUnused]

def RowAvailabilityChecks (W : RowEntry D R T) (K : Fin D.mesh.count)
    (target : CellVar D.mesh K (R.layouts K)) (source : Fin n → CellVar D.mesh K (R.layouts K)) : Prop :=
  RankChecks (fun o => (W.rank K (source (o 0)) : ℤ))
    (fun o => activeTag (W.reason K (source (o 0)))) (W.rank K target : ℤ)

theorem RowAvailabilityChecks.at {W : RowEntry D R T} {target : CellVar D.mesh K (R.layouts K)}
    {source : Fin n → CellVar D.mesh K (R.layouts K)} (h : RowAvailabilityChecks W K target source)
    (i : Fin n) : AvailableBefore W K target (source i) := by
  have verdict := RankChecks.at h i
  change ((W.rank K (source i) : ℤ) < (W.rank K target : ℤ)) ∧
    0 < activeTag (W.reason K (source i)) at verdict
  exact ⟨by exact_mod_cast verdict.1, (activeTag_pos _).mp verdict.2⟩

/-- Apply the finite rank and reason-tag checks to the normal row's actual sources. -/
structure NormalRankChecks (W : RowEntry D R T) (q : NormalChoice (R:=R) (K:=K) d)
    (pdeg : ℕ) (bound : pdeg + 1 ≤ (normalLayout R K d).degSide + 2) : Prop where
  corner : ∀ (e : Fin 2) (c : Fin (normalLayout R K d).cornerCount),
    (normalLayout R K d).segEnd q.side e = some c → RowAvailabilityChecks W K d (q.cornerSource c)
  degree : RowAvailabilityChecks W K d q.degreeSource
  moments : ∀ i : Fin (pdeg+1), RowAvailabilityChecks W K d (q.momentSource bound i)

theorem NormalIndexChecks.of_rankChecks (W : RowEntry D R T) (q : NormalChoice (R:=R) (K:=K) d) (pdeg : ℕ)
    (datum : d.2 = CellDatum.sideGradient q.mode q.side q.gradientComponent q.degree)
    (bound : pdeg + 1 ≤ (normalLayout R K d).degSide + 2) (h : NormalRankChecks W q pdeg bound) :
    NormalIndexChecks W q pdeg :=
  ⟨datum, bound, fun e c he a => (h.corner e c he).at a, h.degree.at, fun i => (h.moments i).at⟩

end AlpogeBuckmaster.Translation.TreeRowReason
