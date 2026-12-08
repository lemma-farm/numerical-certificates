import Translation.CellReductionInstalledOffset
import Translation.CellReductionInstalledPivot

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode CellCalculusRecord
open InstanceData.Reduction (Layout parameters rowLayout)
open InstanceData.Reduction.Native (Sources)
noncomputable section

set_option maxRecDepth 2400
set_option maxHeartbeats 1000000

variable {s : Layout n width c e m} {extra : ℕ}
local notation "P" => Data s extra
local notation "S" => RowActuators.Layout.rowShift (rowLayout s)
variable (l : Record s extra) (rows : ResolvedCoefficientRows (Data s extra) (rowLayout s).rowShift)
  (basis : BasisFields (Data s extra) n)
  (b : NativePivotBases (Data s extra) (rowLayout s).rowShift) (inverse : NativeInverses l)
  (reps : Finset (ℤ × ℤ)) (secants : SecantTable s.weights.bounds.labels)
  (src : Sources s (Data s extra)) (shells : ℕ)
  (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])

local notation "pivots" => installedNativePivots l b inverse
local notation "base" => installedOffset (s := s) (extra := extra) l rows basis pivots reps secants src shells offset
local notation "basisCheck" => CellCalculusRecord.Layout.pivotBasisCertificate (CellCalculusRecord.FiniteLayout.toLayout (installedRecord s extra l)) b

/-- Check the pivot bases on the installed offset tensor. The cell, degree,
pivot inverse and model queries already occur in the prefix. -/
def installedOffsetPivots :=
  join (identityView P) (identityView P) base basisCheck

variable (w : (installedOffsetPivots l rows basis b inverse reps secants src shells offset).witness)

def offsetFromPivots : (base).witness :=
  firstWitness (identityView P) (identityView P) base basisCheck w

def basisFromPivots : (basisCheck).witness :=
  lastWitness (identityView P) (identityView P) base basisCheck w

theorem basisFromPivots_val :
    (basisFromPivots l rows basis b inverse reps secants src shells offset w).val = w.val := rfl

def completeFromPivots : (completeCellCertificate (s := s) (extra := extra) l rows basis pivots).witness :=
  cellFromInstalled (s := s) (extra := extra) l rows basis pivots reps secants src shells offset
    (offsetFromPivots l rows basis b inverse reps secants src shells offset w)

theorem completeFromPivots_val :
    (completeFromPivots l rows basis b inverse reps secants src shells offset w).val = w.val := rfl

include w in
theorem degreesFromPivots : CellCalculusLayout.positiveDegrees S :=
  degreesFromInstalled (s := s) (extra := extra) l rows basis pivots reps secants src shells offset
    (offsetFromPivots l rows basis b inverse reps secants src shells offset w)

set_option maxHeartbeats 850000 in
/-- The native basis check identifies the pivot block used in the complete
cell tests on the same parent tensor. -/
theorem linkedFromPivots :
    ∀ K ι, (((pivots).values K ι).eval (.cons w.val .nil)).get .here =
      (((installedRecord s extra l).toLayout.plan w.val).selection K ι).blockTensor := by
  let v := completeFromPivots l rows basis b inverse reps secants src shells offset w
  let bv := basisFromPivots l rows basis b inverse reps secants src shells offset w
  have same : v.val = w.val :=
    completeFromPivots_val l rows basis b inverse reps secants src shells offset w
  have pass : IncludedAt v.val (basisCheck).premise (basisCheck).conclusion := same.symm ▸ bv.property
  have linked := installedNativeLinked_of_pass (s := s) (extra := extra) (b := b) (inverse := inverse) v pass
  rwa [same] at linked

end
end AlpogeBuckmaster.Translation.CellReduction
