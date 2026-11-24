import Translation.CellReductionScalarTail
import Translation.CellReductionOffset
import Translation.CellReductionNativeEnclosure
import Translation.CellReductionScalarBudgets
import Translation.CellReductionScalarInclusion

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode
open InstanceData.Reduction (Layout parameters)
open InstanceData.Reduction.Native (Sources)
noncomputable section

private def capSign : Region R0 [R0] :=
  ⟨[[]], tensorMap [b,ε] =>
    letTensor res : R0 := ∑ᵀ over [b,ε] => b + ε;
    yieldTensors [res]⟩

private def signRegion (s : Layout n width c e m) (src : Sources s P) (j : Fin (parameters s)) : Region P [R0] :=
  PotentialEntry.onView (AdjointDefectScalars.capMap src.adjointDefects j .total) capSign

private def signRegions (s : Layout n width c e m) (src : Sources s P) : List (Region P [R0]) :=
  ((List.finRange (parameters s)).filter (OffsetEnclosure.shiftLayout s.base.base.base).adjoint).map (signRegion s src)

private def inclusionBase (s : Layout n width c e m) (src : Sources s P) : Certificate P [R0] :=
  ⟨PotentialEntry.positiveSlack P, (signRegions s src).foldr Region.inter ⟨[], .ret .nil⟩⟩

private def installSources (s : Layout n width c e m) (src : Sources s P)
    (reduction : TensorMap [P] [InstanceData.Reduction.Data s])
    (input : TensorMap [P] [InstanceScalars.Data s])
    (blocks : ScalarTail.Blocks s P degree terms) : Sources s P :=
  ({ src with reduction := reduction } : Sources s P).withScalarBudgets
    (ScalarTail.budgetInput s input blocks)

private def attachInclusion (s : Layout n width c e m) (src : Sources s P)
    (shells : ℕ) (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (pairing : TensorMap [P] [ReductionActuatorPairing.Data s.base degree]) : Certificate P [R0] :=
  ReductionEntriesPacked.inclusionCertificate (InstanceData.Reduction.Native.entriesLayout s src shells offset)
    pairing (inclusionBase s src)

section
set_option allowUnsafeReducibility true in
attribute [local irreducible] Data
variable {n width c e m degree terms : ℕ}
variable (s : Layout n width c e m) (extra : ℕ)

set_option maxHeartbeats 800000 in
def scalarSources (blocks : ScalarTail.Blocks s (Data s extra) degree terms) (src : Sources s (Data s extra)) : Sources s (Data s extra) :=
  @installSources n width c e m (Data s extra) degree terms s src
    (reductionInput s extra) (instanceInput s extra) blocks

set_option maxHeartbeats 800000 in
def scalarInclusionCertificate (blocks : ScalarTail.Blocks s (Data s extra) degree terms)
    (src : Sources s (Data s extra)) (shells : ℕ)
    (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)]) :
    Certificate (Data s extra) [R0] := by
  let source : Sources s (Data s extra) := scalarSources s extra blocks src
  let pairing : TensorMap [Data s extra] [ReductionActuatorPairing.Data s.base degree] :=
    @ScalarTail.actuatorPairingInput n width c e m (Data s extra) degree terms s (instanceInput s extra) blocks
  exact @attachInclusion n width c e m (Data s extra) degree s source shells offset pairing

private abbrev OffsetTests :=
  JointTests (JointTests (Tests s) (WeightEnclosure.Cumulative.WithSecantTests s)) (ReductionAdjoint.Tests s.base)

private abbrev TailTests :=
  JointTests (JointTests (OffsetTests s)
    (ReductionDefectRowsPacked.Tests s.base (ReductionDefectRowsPacked.rowCount s.base))) (ReductionScalars.Tests s.base)

variable (blocks : ScalarTail.Blocks s (Data s extra) degree terms)
  (programs : Programs (Data s extra) n (parameters s)) (reps : Finset (ℤ × ℤ))
  (secants : SecantTable s.weights.bounds.labels) (src : Sources s (Data s extra)) (shells : ℕ)
  (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])

attribute [local irreducible] withOffset withEnclosure ReductionDefectRowsPacked.nativeCertificate
  ReductionScalarsStiff.certificate

set_option maxHeartbeats 800000 in
private def attachedTail (blocks : ScalarTail.Blocks s (Data s extra) degree terms)
    (programs : Programs (Data s extra) n (parameters s)) (reps : Finset (ℤ × ℤ))
    (secants : SecantTable s.weights.bounds.labels) (src : Sources s (Data s extra)) (shells : ℕ)
    (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)]) :
    Certificate (Data s extra) (TailTests s) := by
  let base : Certificate (Data s extra) (OffsetTests s) :=
    @withOffset n width c e m s extra programs reps secants src shells offset
  exact @ScalarTail.certificate n width c e m (Data s extra) degree terms (OffsetTests s) s (instanceInput s extra)
    blocks base

set_option maxHeartbeats 800000 in
/-- Append all scalar tests to the passing cell and offset parent. Both native
inclusion and native row programs read the same checked pairing and cap blocks. -/
def withScalarChecks (blocks : ScalarTail.Blocks s (Data s extra) degree terms)
    (programs : Programs (Data s extra) n (parameters s)) (reps : Finset (ℤ × ℤ))
    (secants : SecantTable s.weights.bounds.labels) (src : Sources s (Data s extra)) (shells : ℕ)
    (offset : TensorMap [Data s extra] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)]) :
    Certificate (Data s extra) (JointTests (TailTests s) [R0]) := by
  let tail : Certificate (Data s extra) (TailTests s) := attachedTail s extra blocks programs reps secants src shells offset
  let inclusion : Certificate (Data s extra) [R0] := scalarInclusionCertificate s extra blocks src shells offset
  exact @join (Data s extra) (Data s extra) (Data s extra) (TailTests s) [R0] (identityView (Data s extra)) (identityView (Data s extra)) tail inclusion

attribute [local irreducible] join ScalarTail.certificate ScalarTail.withRows
  InstanceScalars.certificate InstanceData.Reduction.certificate ReductionAdjoint.certificate
  LinkedPotentials.certificate RowFamily.certificate CellMesh.certificate
set_option maxHeartbeats 650000

def scalarTailWitness (w : (withScalarChecks s extra blocks programs reps secants src shells offset).witness) : (attachedTail s extra blocks programs reps secants src shells offset).witness := by
  unfold withScalarChecks at w
  exact firstWitness (P := (Data s extra)) (A := (Data s extra)) (B := (Data s extra)) (T := TailTests s) (U := [R0])
    (identityView (Data s extra)) (identityView (Data s extra)) (attachedTail s extra blocks programs reps secants src shells offset)
    (scalarInclusionCertificate s extra blocks src shells offset) w

def scalarInclusionWitness (w : (withScalarChecks s extra blocks programs reps secants src shells offset).witness) : (scalarInclusionCertificate s extra blocks src shells offset).witness := by
  unfold withScalarChecks at w
  exact lastWitness (P := (Data s extra)) (A := (Data s extra)) (B := (Data s extra)) (T := TailTests s) (U := [R0])
    (identityView (Data s extra)) (identityView (Data s extra)) (attachedTail s extra blocks programs reps secants src shells offset)
    (scalarInclusionCertificate s extra blocks src shells offset) w

def offsetOfScalarChecks (w : (withScalarChecks s extra blocks programs reps secants src shells offset).witness) : (withOffset s extra programs reps secants src shells offset).witness :=
  ScalarTail.parentWitness s (instanceInput s extra) blocks (withOffset s extra programs reps secants src shells offset)
    (scalarTailWitness s extra blocks programs reps secants src shells offset w)

theorem offsetOfScalarChecks_value (w : (withScalarChecks s extra blocks programs reps secants src shells offset).witness) :
    (offsetOfScalarChecks s extra blocks programs reps secants src shells offset w).val = w.val := rfl

def instanceOfScalarChecks (w : (withScalarChecks s extra blocks programs reps secants src shells offset).witness) : (InstanceScalars.certificate s).witness :=
  instanceWitness (cellsOfEnclosure s extra programs reps secants
    (enclosureOfOffset s extra programs reps secants src shells offset
      (offsetOfScalarChecks s extra blocks programs reps secants src shells offset w)))

theorem instanceOfScalarChecks_value (w : (withScalarChecks s extra blocks programs reps secants src shells offset).witness) :
    (instanceOfScalarChecks s extra blocks programs reps secants src shells offset w).val =
      PotentialEntry.read (instanceInput s extra) w.val := rfl

def scalarRowsWitness (w : (withScalarChecks s extra blocks programs reps secants src shells offset).witness) : (ScalarTail.RowsCertificate s degree terms).witness :=
  ScalarTail.rowsWitness s (instanceInput s extra) blocks (withOffset s extra programs reps secants src shells offset)
    (scalarTailWitness s extra blocks programs reps secants src shells offset w)

theorem scalarRowsWitness_value (w : (withScalarChecks s extra blocks programs reps secants src shells offset).witness) :
    (scalarRowsWitness s extra blocks programs reps secants src shells offset w).val =
      PotentialEntry.read (ScalarTail.rowsInput s (instanceInput s extra) blocks) w.val := rfl

def scalarStiffWitness (w : (withScalarChecks s extra blocks programs reps secants src shells offset).witness) : (ReductionScalarsStiff.certificate s.base).witness :=
  ScalarTail.stiffWitness s (instanceInput s extra) blocks (withOffset s extra programs reps secants src shells offset)
    (scalarTailWitness s extra blocks programs reps secants src shells offset w)

theorem scalarStiffWitness_value (w : (withScalarChecks s extra blocks programs reps secants src shells offset).witness) :
    (scalarStiffWitness s extra blocks programs reps secants src shells offset w).val =
      InstanceScalars.projectedData s (instanceOfScalarChecks s extra blocks programs reps secants src shells offset w).val :=
  ScalarTail.scalar_read s (instanceInput s extra) w.val

end

end
end AlpogeBuckmaster.Translation.CellReduction
