import Translation.CellReduction
import Certificate.InstanceDataReductionSecantCertificate
import Certificate.WeightEnclosureReductionPrograms

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates
open InstanceData.Reduction (Layout parameters)
open WeightEnclosure.Cumulative (SecantLayout withSecantCertificate sharedPrograms)
noncomputable section

/-- One pair of curvature allowances for each harmonic in the actual enclosure catalog. -/
structure SecantTable (labels : Finset (ℤ × ℤ)) where
  radiusDenominator : ℕ
  curvature : labels → ℕ × ℕ
  physicalCurlCurvature : ℕ

def SecantTable.layout (b : SecantTable labels) : SecantLayout where
  radiusDenominator := b.radiusDenominator
  gradientCurvature β := if h : β ∈ labels then (b.curvature ⟨β,h⟩).1 else 0
  modalCurlCurvature β := if h : β ∈ labels then (b.curvature ⟨β,h⟩).2 else 0
  physicalCurlCurvature := b.physicalCurlCurvature

variable (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
  (reps : Finset (ℤ × ℤ)) (k : SecantTable s.weights.bounds.labels)

/-- The enclosure and its secants see the original reduction prefix of the
cell tensor. Cell and enclosure queries retain their independent domains. -/
def withEnclosure :=
  join (identityView (Data s extra)) (reductionInput s extra)
    (certificate s extra a) (withSecantCertificate s (sharedPrograms s) reps k.layout)

def cellsOfEnclosure (w : (withEnclosure s extra a reps k).witness) :
    (certificate s extra a).witness := firstWitness _ _ _ _ w

def enclosureOfCells (w : (withEnclosure s extra a reps k).witness) :
    (withSecantCertificate s (sharedPrograms s) reps k.layout).witness := lastWitness _ _ _ _ w

theorem enclosureData_eq (w : (withEnclosure s extra a reps k).witness) :
    (enclosureOfCells s extra a reps k w).val = (reductionWitness (cellsOfEnclosure s extra a reps k w)).val :=
  (reductionWitness_val (cellsOfEnclosure s extra a reps k w)).symm

attribute [local irreducible] withEnclosure withSecantCertificate sharedPrograms Region.Mem

/-- The cell and enclosure checks refer to the very same reduction prefix. -/
theorem cell_enclosure_of_valid (h : (withEnclosure s extra a reps k).Valid) :
    ∃ w : (certificate s extra a).witness,
      a.Checked w.val ∧ IncludedAt (reductionWitness w).val
        (withSecantCertificate s (sharedPrograms s) reps k.layout).premise
        (withSecantCertificate s (sharedPrograms s) reps k.layout).conclusion := by
  obtain ⟨v, hv⟩ := h
  let both : (withEnclosure s extra a reps k).witness := ⟨v,hv⟩
  let original := cellsOfEnclosure s extra a reps k both
  have passed := (enclosureOfCells s extra a reps k both).property
  rw [enclosureData_eq s extra a reps k both] at passed
  exact ⟨original, checked_of_witness original, passed⟩

end
end AlpogeBuckmaster.Translation.CellReduction
