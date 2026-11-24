import Translation.TreeRowNativePartChecks

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode Breakdown.CertCell Assembly
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open TreeCandidate.Program TreeRowReason
open CellCalculusRecord (FiniteLayout)
open private guard from Translation.TreeCandidateGaugeProgram
open private guard_of_mem from Translation.TreeRowNativePartChecks
open private gaugePartMetadata_iff from Translation.TreeRowReasonPartMetadata
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}
variable {p : TreeCandidate.Static.Plan l}

/-- Each deleted gauge address is compared with the chosen label and dictionary key. -/
def retainedRegions (p : TreeCandidate.Static.Plan l) (label : ℤ × ℤ) (id : Fin p.keys) :
    List (Region P (Tests p.width)) :=
  (List.finRange p.gaugeClasses).map fun c =>
    guard (decide (¬ (p.gauge.labels c = label ∧ p.gauge.deleted c = id)))

theorem retainedAtKey_of_passes (p : TreeCandidate.Static.Plan l) (w : Tensor Q)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues)
    (d : TreeCandidate.Tables (p.realize w D same keys)) (gauge : d.gauge = p.gauge)
    (v : Tensor P) (label : ℤ × ℤ) (id : Fin p.keys) (key : SkeletonKey)
    (matched : keys.dictionary id = key)
    (pass : ∀ r ∈ retainedRegions (P := P) p label id, r.Mem v (tests (fun _ => 0) 1)) :
    RetainedAtKey (p.realize w D same keys) d label key := by
  refine ⟨id,matched,?_⟩
  intro c
  apply (metadataMismatchChecks_iff _).2
  intro equal
  have bad := (gaugePartMetadata_iff _ d label id c).1 equal
  rw [gauge] at bad
  have check := guard_of_mem (decide (¬ (p.gauge.labels c = label ∧ p.gauge.deleted c = id))) v
    (pass _ (List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩))
  exact (of_decide_eq_true check) bad

end
end AlpogeBuckmaster.Translation.TreeRowNative
