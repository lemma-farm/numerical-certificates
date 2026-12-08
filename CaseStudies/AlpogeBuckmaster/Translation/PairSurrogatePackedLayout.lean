import Certificate.PairSurrogateNativeColumns
import Translation.PairSurrogateSampler
import Translation.CellCalculusRecord
import Translation.CellLeafQuery
import Translation.EntryChargeDataReplay

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode ComplexNode AssemblyGamma CellCalculusRecord TensorMap
open private packModeFields packModeFields_eval from Translation.EntryChargeDataReplay
open private box from Translation.CellLeafQuery
open Breakdown.CertCell
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n}

/-- Raw numerical columns. The pairing rows, mesh, slack labels and their
weights are taken directly from the existing cell record layout. -/
structure PackedLayout (l : FiniteLayout P s k) where
  actuators : ActuatorSupport.Layout P n k
  errorDegree : ℕ
  radius : Fin n → TensorMap [P] [R0]
  curvature : Fin n → Fin k → l.pairLabels → TensorMap [P] [R0]
  envelope : ∀ K, Fin (l.slackCount K) → Fin k → TensorMap [P] [PolynomialCoefficients 1 errorDegree]
  cap : Fin n → TensorMap [P] [R0]
  global : TensorMap [P] [R0]

variable {l : FiniteLayout P s k}

def PackedLayout.slackIndex (_ : PackedLayout l) (K : Fin n) (ι : l.pairLabels) :
    Option (Fin (l.slackCount K)) := by
  classical
  exact if h : ∃ j, l.slackLabel K j = ι then some (Classical.choose h) else none

def PackedLayout.errorColumn (a : PackedLayout l) (K : Fin n) (i : Fin k)
    (ι : l.pairLabels) : TensorMap [P] [PolynomialCoefficients 1 a.errorDegree] :=
  (a.slackIndex K ι).elim (zeroEnvelope a.errorDegree) (fun j => a.envelope K j i)

def PackedLayout.walls (_ : PackedLayout l) (K : Fin n) : TensorMap [P] [Vec 4] :=
  (l.toLayout.endpoints K).pipeMaps packModeFields

theorem PackedLayout.walls_eq (a : PackedLayout l) (w : Tensor P) (K : Fin n) :
    CellLeafQuery.decodeBox (a.walls K) w = (l.toLayout.mesh w).box K := by
  unfold CellLeafQuery.decodeBox box PackedLayout.walls
  rw [pipeMaps_eval, l.toLayout.endpoints_eq, packModeFields_eval]
  rfl

def PackedLayout.rowCheck (a : PackedLayout l) (m : ℕ) (K : Fin n) (i : Fin k)
    (ι : l.pairLabels) : Region P Tests :=
  let v := actuatorModeMap (a.actuators.chart i) ((a.actuators.members i).map ProfileField.CompactMember.rep)
    (labelHarmonic m ι.1)
  let target := (l.pairCoefficients K).pipeMaps
    (targetSlice _ _ _ (Fintype.equivFin l.pairLabels ι) (finSumFinEquiv (.inl i : Weight k)))
  row v (a.actuators.field i) target (a.errorColumn K i ι) (a.walls K) (a.radius K)
    (a.curvature K i ι)

def PackedLayout.localKappa (_ : PackedLayout l) (K : Fin n) : TensorMap [P] [R0] :=
  l.kappa.pipeMaps (vectorEntry n K)

def PackedLayout.weight (_ : PackedLayout l) (K : Fin n) (j : Fin (l.slackCount K)) :
    TensorMap [P] [R0] :=
  (l.slackWeights K).pipeMaps (vectorEntry _ j)

def PackedLayout.errorMoment (a : PackedLayout l) (K : Fin n) (j : Fin (l.slackCount K))
    (i : Fin k) : TensorMap [P] [R0] :=
  ((a.envelope K j i).pairMaps (l.toLayout.endpoints K)).pipeMaps (envelopeIntegral a.errorDegree)

def PackedLayout.cost (a : PackedLayout l) (K : Fin n) : TensorMap [P] [R0] :=
  total ((List.finRange (l.slackCount K)).map fun j =>
    ((total ((List.finRange k).map fun i => a.errorMoment K j i)).pairMaps (a.weight K j)).pipeMaps divideCost)

def PackedLayout.totalCost (a : PackedLayout l) : TensorMap [P] [R0] :=
  total ((List.finRange n).map a.localKappa ++ (List.finRange n).map a.cap)

def PackedLayout.cellTests (a : PackedLayout l) (m : ℕ) (K : Fin n) : List (Region P Tests) :=
  [positiveScalar (a.radius K), weakMargin (a.localKappa K) zeroScalar, weakMargin (a.cap K) (a.cost K)] ++
  ((List.finRange (l.slackCount K)).map fun j => positiveScalar (a.weight K j)) ++
  ((List.finRange k).flatMap fun i => l.pairLabels.attach.toList.map (a.rowCheck m K i))

def PackedLayout.actuatorArgs (_ : PackedLayout l) :
    TensorMap (P :: Tests) (P :: ActuatorSupport.Tests) :=
  tensorMap [data,u,v,_q,ε] => yieldTensors [data,ε,u,v]

def PackedLayout.actuatorCheck (a : PackedLayout l) : Region P Tests :=
  let c := (ActuatorSupport.certificate a.actuators).conclusion
  ⟨c.shapes, a.actuatorArgs.pipeMaps c.residuals⟩

def PackedLayout.tests (a : PackedLayout l) (m : ℕ) : List (Region P Tests) :=
  a.actuatorCheck :: weakMargin a.global a.totalCost :: (List.finRange n).flatMap (a.cellTests m)

def PackedLayout.certificate (a : PackedLayout l) (m : ℕ) : Certificate P Tests :=
  Native.certificate (a.tests m)

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
