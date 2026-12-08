import Certificate.TreeGaugeKeys
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.TreeGauge
open Breakdown.CertCell Breakdown.CellCert.CellCoordinates
noncomputable section

/-- The flag is determined by the actual key constructor and its mode. -/
def pressureZero : SkeletonKey → Bool
  | .pressure n .. => decide (n = 0)
  | _ => false

theorem pressureZero_iff (key : SkeletonKey) :
    pressureZero key = true ↔
      ∃ rad lev lo hi t d, key = SkeletonKey.pressure 0 rad lev lo hi t d := by
  cases key <;> simp [pressureZero]

/-- Match the static tables to the paper data. The deleted-key label is
supplied by its class rather than stored in a second table. -/
structure CodesMatch (G : GaugeKey.GaugeKeyValues) (a : Codes G.count keys)
    (dictionary : Fin keys → SkeletonKey) : Prop where
  labels : G.classLabel = a.labels
  conjugate : G.conjClass = a.conjugate
  deleted : ∀ e, G.deletedKey e = (a.labels e,dictionary (a.deleted e))
  incidence : G.incidence = a.incidence
  inverse : G.incidenceInv = a.inverse

/-- The discrete checks give all fields of the paper gauge condition except
the two statements about pressure weights. -/
theorem gaugeValues_of_checks (G : GaugeKey.GaugeKeyValues) (a : Codes G.count keys)
    (dictionary : Fin keys → SkeletonKey) (m : CodesMatch G a dictionary)
    (checks : codesPass a (pressureZero ∘ dictionary) = true)
    (weight : ∀ e, G.deletedWeight e ≠ 0)
    (mat : ∀ e c, G.matrix e c = G.weightedIncidence e c) : G.Conditions := by
  have discrete := Bool.and_eq_true_iff.mp checks
  have cls := of_decide_eq_true discrete.1
  have inv := of_decide_eq_true discrete.2
  have del (e : Fin G.count) : (G.deletedKey e).2 = dictionary (a.deleted e) :=
    congrArg Prod.snd (m.deleted e)
  constructor
  · intro c
    rw [m.labels]
    exact (cls c).1
  · intro c
    rw [m.conjugate]
    exact (cls c).2.1
  · intro c
    rw [m.labels,m.conjugate]
    exact (cls c).2.2.1
  · intro c
    rw [m.labels,m.conjugate]
    exact (cls c).2.2.2.1
  · intro e
    rw [m.deleted,m.labels]
  · intro e
    rw [m.conjugate,del,del,(cls e).2.2.2.2.1]
  · intro e
    rw [del]
    exact (pressureZero_iff _).mp (cls e).2.2.2.2.2
  · exact weight
  · exact mat
  · intro c c'
    rw [m.inverse,m.incidence]
    exact (inv c c').1
  · intro e e'
    rw [m.incidence,m.inverse]
    exact (inv e e').2.1
  · intro c e
    rw [m.inverse,m.conjugate]
    exact (inv c e).2.2.1
  · intro c e
    rw [m.inverse,m.labels]
    exact fun h => (inv c e).2.2.2.resolve_left h

end
end AlpogeBuckmaster.Translation.TreeGauge
