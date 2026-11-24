import Translation.TreeCandidateKeyColumns
import Translation.TreeCandidateDatumKeyViews
import Translation.TreeGaugeStack
import Translation.TreeRowNative

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates RealNode Breakdown.CertCell
open CellCalculusRecord (FiniteLayout NativeVar)
open CellReductionCredit (ScalarMap scalarAt scalarAt_eval scalarCoord)
open Program
open ComplexNode.CoordinateEvaluation
open TreeGaugePhysical (stackScalars stackScalars_read)
noncomputable section

private def columnAt : Fin 8 → KeyColumn :=
  ![.kind, .mode, .radial, .level, .lower, .upper, .component, .degree]

private def squaredDistanceKernel : TensorMap [Vec 8,Vec 8] [R0] :=
  tensorMap [a,b] =>
    letTensor out : R0 := ∑ᵀ over [a[i] as x,b[j] as y] => δ[i,j] * (x-y)^2;
    yieldTensors [out]

/-- Compare the eight real columns in the native skeleton-key code. -/
private def squaredDistance (a b : KeyColumn → ScalarMap P) : ScalarMap P :=
  ((stackScalars (a ∘ columnAt)).pairMaps (stackScalars (b ∘ columnAt))).pipeMaps
    squaredDistanceKernel

private def separation (m : ScalarMap P) : Region P (Tests width) :=
  ⟨[[]], static m⟩

private def equalityKernel : TensorMap [R0,R0] [R0] :=
  tensorMap [d,ε] =>
    letTensor out : R0 := ∑ᵀ over [d,ε] => ε-d;
    yieldTensors [out]

private def agreement (m : ScalarMap P) : Region P (Tests width) :=
  fromKernel (ss := [[]]) ((static m).pairMaps slack) equalityKernel

/-- Each native variable addresses the intended dictionary entry. -/
abbrev KeyAddress (s : RowShift.Layout n) (keys : ℕ) :=
  ∀ K, NativeVar s K → Fin keys

variable {s : RowShift.Layout n} {l : FiniteLayout Q s k}

private def nativeVariables (l : FiniteLayout Q s k) (K : Fin n) : List (NativeVar s K) :=
  (List.finRange (l.rowCount K)).filterMap fun i =>
    match (l.cellRow K).symm i with
    | .inl (.inl a) => some a
    | _ => none

variable (l) (q : KeyTable Q s keys) (cellView : Values P Q)

def KeyTable.columnMap (i : Fin keys) (c : KeyColumn) : ScalarMap P :=
  cellView.pipeMaps ((q.dictionary i).columnMap (datumKeyColumn l) c)

private def nativeColumnMap (K : Fin n) (a : NativeVar s K) (c : KeyColumn) : ScalarMap P :=
  cellView.pipeMaps (datumKeyColumn l K a c)

private def separationRegions (width : ℕ) : List (Region P (Tests width)) :=
  (List.finRange keys).flatMap fun i =>
    ((List.finRange keys).filter fun j => i < j).map fun j =>
      separation (squaredDistance (q.columnMap l cellView i) (q.columnMap l cellView j))

private def agreementRegions (address : KeyAddress s keys) (width : ℕ) :
    List (Region P (Tests width)) :=
  (List.finRange n).flatMap fun K =>
    (nativeVariables l K).map fun a =>
      agreement (squaredDistance (q.columnMap l cellView (address K a)) (nativeColumnMap l cellView K a))

/-- Test distinct dictionary entries once per pair and compare every addressed datum with its entry. -/
def KeyTable.dictionaryRegions (address : KeyAddress s keys) (width : ℕ) :
    List (Region P (Tests width)) :=
  separationRegions l q cellView width ++ agreementRegions l q cellView address width

def KeyTable.dictionaryCertificate (address : KeyAddress s keys) (width : ℕ) :
    Certificate P (Tests width) :=
  Program.certificate (q.dictionaryRegions l cellView address width)

end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
