import Translation.CellReductionEnclosure
import Translation.InstanceDataReductionNativePacked
import Translation.OffsetEnclosureCheckedPrograms

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode
open InstanceData.Reduction (Layout parameters)
open InstanceData.Reduction.Native (Sources entriesLayout)
noncomputable section

variable (s : Layout n width c e m) (extra : ℕ) (a : Programs (Data s extra) n (parameters s))
  (reps : Finset (ℤ × ℤ)) (k : SecantTable s.weights.bounds.labels)
  (src : Sources s (Data s extra)) (shells : ℕ)
  (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])

/-- Attach the pairing and far-field offset tests at the exact prefix used
to decode the paper's offset coefficients and errors. -/
def withOffset :=
  let source := { src with reduction := reductionInput s extra }
  join (identityView (Data s extra)) (entriesLayout s source shells offset).reduction
    (withEnclosure s extra a reps k) (ReductionOffset.checkedPrograms s.base shells)

def enclosureOfOffset (w : (withOffset s extra a reps k src shells offset).witness) :
    (withEnclosure s extra a reps k).witness := firstWitness _ _ _ _ w

def offsetOfEnclosure (w : (withOffset s extra a reps k src shells offset).witness) :
    (ReductionOffset.checkedPrograms s.base shells).witness := lastWitness _ _ _ _ w

theorem offsetData_eq (w : (withOffset s extra a reps k src shells offset).witness) :
    (offsetOfEnclosure s extra a reps k src shells offset w).val =
      PotentialEntry.read (entriesLayout s { src with reduction := reductionInput s extra } shells offset).reduction w.val :=
  rfl

end
end AlpogeBuckmaster.Translation.CellReduction
