import Translation.CellReductionInstalledModel
import Translation.CellReductionOffset
import Translation.CellReductionJoinIff
import Translation.CellReductionPositiveDegrees

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode
open InstanceData.Reduction (Layout parameters rowLayout)
open CellCalculusRecord (ParameterSlices)
noncomputable section
set_option maxRecDepth 2400
set_option maxHeartbeats 1200000

variable {s : Layout n width c e m} {extra : ℕ}
local notation "P" => Data s extra
variable (l : Record s extra) (rows : ResolvedCoefficientRows (Data s extra) (rowLayout s).rowShift) (basis : BasisFields (Data s extra) n)
    (pivots : ParameterSlices (installedRecord s extra l).toLayout)
    (reps : Finset (ℤ × ℤ)) (secants : SecantTable s.weights.bounds.labels)
    (src : InstanceData.Reduction.Native.Sources s (Data s extra)) (shells : ℕ)
    (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])

local notation "offsetCert" => withOffset s extra (installedPrograms (s := s) (extra := extra) l rows basis) reps secants src shells offset
local notation "modelCert" => Model.certificate (installedModelLayout s extra)
local notation "idView" => identityView P

/-- Extend the offset/enclosure prefix by the cell pivot, model and degree
tests. The cell, scalar and reduction tests in the prefix occur only once. -/
def installedOffset :=
  withPositiveDegrees (rowLayout s).rowShift <| join idView idView (join idView idView offsetCert pivots.certificate) modelCert

variable (v : (installedOffset (s := s) (extra := extra) l rows basis pivots reps secants src shells offset).witness)

local notation "pivotCert" => join idView idView offsetCert pivots.certificate
local notation "upperCert" => join idView idView pivotCert modelCert

private def pivotModelPass : (upperCert).witness :=
  beforePositiveDegrees (rowLayout s).rowShift upperCert v

def offsetFromInstalled : (offsetCert).witness :=
  let v1 := pivotModelPass (s := s) (extra := extra) l rows basis pivots reps secants src shells offset v
  let v2 := firstWitness idView idView pivotCert modelCert v1
  firstWitness idView idView offsetCert pivots.certificate v2

attribute [local irreducible] join installedPrograms Model.certificate withOffset ParameterSlices.certificate

/-- The original complete cell certificate follows on exactly the parent
that passed the larger offset certificate. -/
def cellFromInstalled : (completeCellCertificate (s := s) (extra := extra) l rows basis pivots).witness := by
  let v1 := pivotModelPass (s := s) (extra := extra) l rows basis pivots reps secants src shells offset v
  let v2 := firstWitness idView idView pivotCert modelCert v1
  let off := offsetFromInstalled (s := s) (extra := extra) l rows basis pivots reps secants src shells offset v
  let cell := cellsOfEnclosure s extra (installedPrograms (s := s) (extra := extra) l rows basis) reps secants
    (enclosureOfOffset s extra (installedPrograms (s := s) (extra := extra) l rows basis) reps secants src shells offset off)
  have pivot := (lastWitness idView idView offsetCert pivots.certificate v2).property
  have model := (lastWitness idView idView pivotCert modelCert v1).property
  let original := certificate s extra (installedPrograms (s := s) (extra := extra) l rows basis)
  have combined := (join_included_iff idView idView original pivots.certificate v.val).2 ⟨cell.property,pivot⟩
  exact ⟨v.val, (join_included_iff idView idView (installedCertificate (s := s) (extra := extra)
    l rows basis pivots) modelCert v.val).2 ⟨combined,model⟩⟩

theorem cellFromInstalled_val :
    (cellFromInstalled (s := s) (extra := extra) l rows basis pivots reps secants src shells offset v).val = v.val := rfl

include v in
theorem degreesFromInstalled : CellCalculusLayout.positiveDegrees (rowLayout s).rowShift :=
  positiveDegrees_of_witness (rowLayout s).rowShift upperCert v

end
end AlpogeBuckmaster.Translation.CellReduction
