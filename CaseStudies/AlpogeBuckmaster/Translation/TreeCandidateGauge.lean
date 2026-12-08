import Translation.TreeGaugeKeys

namespace AlpogeBuckmaster.Translation.TreeCandidate
open Breakdown.CertCell Breakdown.CellCert.CellCoordinates
noncomputable section

/-- A gauge endpoint refers to one published key address and one gauge class. -/
structure GaugeEndpoint (classes keys : ℕ) where
  label : ℤ × ℤ
  key : Fin keys
  high : Bool
  owner : Fin classes

def GaugeEndpoint.address (e : GaugeEndpoint classes keys) (dictionary : Fin keys → SkeletonKey) :
    (ℤ × ℤ) × SkeletonKey × Bool :=
  (e.label, dictionary e.key, e.high)

open Classical in
/-- Decode gauge data and use the first endpoint row with the requested address. -/
def decodeGauge (a : TreeGauge.Codes classes keys) (dictionary : Fin keys → SkeletonKey)
    (ends : Fin rows → GaugeEndpoint classes keys) : GaugeKey.GaugeKeyValues where
  count := classes
  classLabel := a.labels
  conjClass := a.conjugate
  deletedKey i := (a.labels i, dictionary (a.deleted i))
  endClass label key high :=
    ((List.finRange rows).find? (fun i => decide ((ends i).address dictionary = (label,key,high)))).map
      (fun i => (ends i).owner)
  incidence := a.incidence
  incidenceInv := a.inverse

theorem decodeGauge_codesMatch (a : TreeGauge.Codes classes keys) (dictionary : Fin keys → SkeletonKey)
    (ends : Fin rows → GaugeEndpoint classes keys) :
    TreeGauge.CodesMatch (decodeGauge a dictionary ends) a dictionary :=
  ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩

theorem decodeGauge_endClass_none (a : TreeGauge.Codes classes keys) (dictionary : Fin keys → SkeletonKey)
    (ends : Fin rows → GaugeEndpoint classes keys) (label : ℤ × ℤ) (key : SkeletonKey) (high : Bool) :
    (decodeGauge a dictionary ends).endClass label key high = none ↔
      ∀ i, (ends i).address dictionary ≠ (label,key,high) := by
  classical
  simp [decodeGauge, List.find?_eq_none]

/-- A row supplies its declared class when all rows at that address agree. -/
theorem decodeGauge_endClass_at (a : TreeGauge.Codes classes keys) (dictionary : Fin keys → SkeletonKey)
    (ends : Fin rows → GaugeEndpoint classes keys) (i : Fin rows)
    (consistent : ∀ j, (ends j).address dictionary = (ends i).address dictionary →
      (ends j).owner = (ends i).owner) :
    (decodeGauge a dictionary ends).endClass (ends i).label (dictionary (ends i).key) (ends i).high =
      some (ends i).owner := by
  classical
  let same (j : Fin rows) := decide ((ends j).address dictionary = (ends i).address dictionary)
  change ((List.finRange rows).find? same).map (fun j => (ends j).owner) = _
  cases h : (List.finRange rows).find? same with
  | none =>
    have miss := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp [same] at miss
  | some j =>
    have hit : same j = true := List.find?_some h
    exact congrArg some (consistent j (of_decide_eq_true hit))

end
end AlpogeBuckmaster.Translation.TreeCandidate
