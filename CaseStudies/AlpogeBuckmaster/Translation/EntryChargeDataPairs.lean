import Auxiliary.EntryChargeDataPairs
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.EntryChargeData
open NumericalCertificates RealNode Breakdown.CertCell
noncomputable section

/-- The local rows index distinct labels of the common pairing support. -/
structure PairSlackTables (cells : ℕ) (pairs : Finset (ℤ × ℤ)) where
  count : Fin cells → ℕ
  label : ∀ K, Fin (count K) ↪ {ι // ι ∈ pairs}
  weights : ∀ K, Tensor (Vec (count K))
  kappa : Tensor (Vec cells)

def PairSlackTables.labelAt (d : PairSlackTables cells pairs) (K : Fin cells) :
    Fin (d.count K) ↪ ℤ × ℤ :=
  (d.label K).trans (Function.Embedding.subtype _)

def PairSlackTables.labelsAt (d : PairSlackTables cells pairs) (K : Fin cells) : Finset (ℤ × ℤ) :=
  Finset.univ.map (d.labelAt K)

def PairSlackTables.weightAt (d : PairSlackTables cells pairs) (K : Fin cells) (ι : ℤ × ℤ) : ℝ :=
  ∑ i, if d.labelAt K i = ι then d.weights K (vecCoord i) else 0

def PairSlackTables.kappaAt (d : PairSlackTables cells pairs) (K : Fin cells) : ℝ :=
  d.kappa (vecCoord K)

def PairSlackTables.Checks (d : PairSlackTables cells pairs) : Prop :=
  ∀ K, PairSlackChecks (d.weights K) (d.kappaAt K)

theorem PairSlackTables.mem_labelsAt (d : PairSlackTables cells pairs) (K : Fin cells) (ι : ℤ × ℤ) :
    ι ∈ d.labelsAt K ↔ ∃ i, d.labelAt K i = ι := by
  simp [PairSlackTables.labelsAt]

theorem PairSlackTables.labelsAt_subset (d : PairSlackTables cells pairs) (K : Fin cells) :
    d.labelsAt K ⊆ pairs := by
  intro ι hι
  obtain ⟨i, rfl⟩ := (d.mem_labelsAt K ι).mp hι
  exact (d.label K i).property

theorem PairSlackTables.weightAt_label (d : PairSlackTables cells pairs) (K : Fin cells)
    (i : Fin (d.count K)) :
    d.weightAt K (d.labelAt K i) = d.weights K (vecCoord i) := by
  simp [PairSlackTables.weightAt, (d.labelAt K).injective.eq_iff]

theorem PairSlackTables.weightAt_of_not_mem (d : PairSlackTables cells pairs) (K : Fin cells)
    (ι : ℤ × ℤ) (hι : ι ∉ d.labelsAt K) : d.weightAt K ι = 0 := by
  have ne (i : Fin (d.count K)) : d.labelAt K i ≠ ι :=
    fun eq => hι ((d.mem_labelsAt K ι).mpr ⟨i, eq⟩)
  simp [PairSlackTables.weightAt, ne]

theorem PairSlackTables.weightAt_pos (d : PairSlackTables cells pairs) (checks : d.Checks)
    (K : Fin cells) (ι : ℤ × ℤ) (hι : ι ∈ d.labelsAt K) : 0 < d.weightAt K ι := by
  obtain ⟨i, rfl⟩ := (d.mem_labelsAt K ι).mp hι
  rw [d.weightAt_label]
  exact ((pairSlackChecks_iff _ _).mp (checks K)).1 (vecCoord i)

theorem PairSlackTables.kappaAt_nonneg (d : PairSlackTables cells pairs) (checks : d.Checks)
    (K : Fin cells) : 0 ≤ d.kappaAt K :=
  ((pairSlackChecks_iff _ _).mp (checks K)).2

/-- Install the exact checked fields in a cell-calculus entry with this pairing support. -/
def withPairSlackTables {D : CellLayerData k C nE nM} (R : CellCalculus.CellCalculusEntry D)
    (d : PairSlackTables D.mesh.count R.pairLabels) : CellCalculus.CellCalculusEntry D :=
  { R with pairSlackLabels := d.labelsAt, pairSlackWeight := d.weightAt, kappaCost := d.kappaAt }

theorem withPairSlackTables_bounds {D : CellLayerData k C nE nM} (R : CellCalculus.CellCalculusEntry D)
    (d : PairSlackTables D.mesh.count R.pairLabels) (checks : d.Checks) :
    let Q := withPairSlackTables R d
    (∀ K, Q.pairSlackLabels K ⊆ Q.pairLabels) ∧
    (∀ K ι, ι ∈ Q.pairSlackLabels K → 0 < Q.pairSlackWeight K ι) ∧
    ∀ K, 0 ≤ Q.kappaCost K :=
  ⟨d.labelsAt_subset, d.weightAt_pos checks, d.kappaAt_nonneg checks⟩

end
end AlpogeBuckmaster.Translation.EntryChargeData
