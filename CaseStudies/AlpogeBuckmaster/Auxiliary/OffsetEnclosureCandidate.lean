import Certificate.OffsetEnclosureCandidate
import Auxiliary.AdjointEnclosureField
import Auxiliary.OffsetEnclosure
import Auxiliary.PotentialLayout
import Translation.InstantiationCandidateData

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open ShiftEnclosure (vectorTensor packedEntry)
open PotentialEntry (read read_pipe)
open private one from Translation.AppendBlock
open private adjointRowInput adjointQuery from Certificate.OffsetEnclosureCandidate
open private dataMap from Certificate.AppendBlock
open private lengthTensor origin from Auxiliary.StepIntegral
noncomputable section

def baseData (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) : Tensor (ReductionCandidate.Data s) :=
  AppendBlock.baseData (blockWidth (count s) m) w

def packedBlock (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) : Tensor (Block s m) :=
  AppendBlock.blockData (baseWidth s) w

def tailHeight (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (row : ℕ) : ℝ :=
  packedEntry (packedBlock s m w) 0 (tailOffset (count s) m row)

def tailBound (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (row : ℕ) : ℝ :=
  packedEntry (packedBlock s m w) 0 (tailOffset (count s) m row+1)

def pairingValue (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (j : Fin (count s))
    (a : Coefficient (count s)) (column : ℕ) : ℝ :=
  packedEntry (packedBlock s m w) (pairingOffset m j a) column

def withPackedOffset (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (O : OffsetExpansionEntry (count s)) :
    OffsetExpansionEntry (count s) :=
  { O with
    offsetCentre j := pairingValue s m w j .centre 0
    centreErr j := pairingValue s m w j .centre 1
    offsetLinear j i := pairingValue s m w j (.linear i) 0
    linearErr j i := pairingValue s m w j (.linear i) 1
    offsetQuad j i l := pairingValue s m w j (.quadratic i l) 0
    quadErr j i l := pairingValue s m w j (.quadratic i l) 1
    farDefect := tailBound s m w 0
    farAdjoint j := tailBound s m w j.val.succ }

def adjointPrefix (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :=
  read (adjointInput s) w

def profile (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :=
  ShiftEnclosure.decodeProfile (shiftLayout s) (read (shiftInput s) w)

def adjoints (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :=
  AdjointCandidate.decodeAdjoint s.base (adjointPrefix s w)

theorem adjointInput_eval (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    (adjointInput s).eval (.cons w .nil) = .cons (adjointPrefix s w) .nil := one _

private theorem radiusOfPhase_eval (a b : ℕ) (w : Tensor (StepPhase.Data a b)) (o : Coord []) :
    ((radiusOfPhase a b).eval (.cons w .nil)).get .here o =
      StepPhase.chartLength (n := a) (d := b) w * StepPhase.edge a b w / (1-StepPhase.edge a b w) := by
  let L := lengthTensor (n := a) (d := b) w
  let K := StepPhase.knotTable a b w
  let E := (ShiftEnclosure.readAt (.here : Slot [Vec (a+3)] _) 1).eval (.cons K .nil)
  have len (u : Coord []) : L u = StepPhase.chartLength (n := a) (d := b) w := by
    have e : u = origin := by funext i; exact Fin.elim0 i
    exact congrArg L e
  have ed (u : Coord []) : E u = StepPhase.edge a b w := by
    rw [show E u = packedEntry K 0 1 from ShiftEnclosure.readAt_eval _ _ _ _]
    unfold packedEntry
    rw [Nat.zero_add, dite_eq_left (show 1 < a+3 by omega)]
    rfl
  change (∑ u : Coord [], ∑ v : Coord [], L u * E v / (((1:ℤ):ℝ)-E v)) = _
  simp [Coord, len, ed]

/-- The ball and exterior residuals use the same radius as the paper entry.
Both length and edge come from the actual shared step data. -/
theorem radiusInput_eval (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    (radiusInput s).eval (.cons w .nil) =
      .cons (scalar (profile s w).matchRadius) .nil := by
  rw [one ((radiusInput s).eval (.cons w .nil))]
  congr 1
  funext o
  change read (radiusInput s) w o = _
  simp only [radiusInput, read_pipe]
  let t := shiftLayout s
  let data := read (shiftInput s) w
  let family := ShiftEnclosure.familyData t data
  let centre := ProfileField.centreData t.chart t.centre t.tangents family
  let phase : Tensor (StepPhase.Data t.chart.stepCells t.chart.stepDegree) :=
    ProfileField.stepData (t.centre.chart t.chart) t.centre.members centre
  change ((radiusOfPhase t.chart.stepCells t.chart.stepDegree).eval (.cons phase .nil)).get .here o = _
  exact (radiusOfPhase_eval t.chart.stepCells t.chart.stepDegree phase o).trans rfl

def testArgs (s : Layout n) (ε t : ℝ) (q : Fin (count s) → ℝ) (y : Space) : Tuple Tensor (Tests s) :=
  .cons (scalar ε) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun u => q (u 0)) (.cons (scalar t) (.cons (vectorTensor y) (.cons (fun _ => 0) .nil)))))))

def sampled (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (ε t : ℝ)
    (q : Fin (count s) → ℝ) (y : Space) : Tuple Tensor (Sample s m) :=
  .cons (baseData s m w) (.cons (packedBlock s m w) (.cons (scalar ε)
    (.cons (fun u => q (u 0)) (.cons (scalar t) (.cons (vectorTensor y) .nil)))))

private theorem dataMap_eval (v : TensorMap [P] [Q]) (w : Tensor P) (x : Tuple Tensor T) :
    (dataMap v T).eval (.cons w x) = v.eval (.cons w .nil) := by
  unfold dataMap
  rw [TensorMap.pipeMaps_eval]
  rfl

theorem sample_eval (s : Layout n) (m : ℕ) (w : Tensor (Data s m))
    (ε t : ℝ) (q : Fin (count s) → ℝ) (y : Space) :
    (sample s m).eval (.cons w (testArgs s ε t q y)) = sampled s m w ε t q y := by
  simp only [sample, blockInputs, TensorMap.pairMaps_eval, dataMap_eval]
  rw [one ((AppendBlock.prefixMap (baseWidth s) (blockWidth (count s) m)).eval (.cons w .nil)),
    one ((AppendBlock.suffixMap (baseWidth s) (blockWidth (count s) m)).eval (.cons w .nil))]
  rfl

theorem adjointValue_eval (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (j : Fin (count s))
    (agree : ProfileField.AgreesWithPaper (adjointLayout s).chart ((adjointLayout s).members j)
      (AdjointShape.fieldData (adjointLayout s) (AdjointCandidate.adjointData s.base
        (adjointPrefix s (baseData s m w))) j))
    (ε t : ℝ) (q : Fin (count s) → ℝ) (y : Space) :
    (adjointValue s m j).eval (sampled s m w ε t q y) =
      .cons (vectorTensor (shapeInfoField (adjoints s (baseData s m w)).params
        ((adjoints s (baseData s m w)).field j) t y)) .nil := by
  let env := sampled s m w ε t q y
  let a := adjointLayout s
  let p := AdjointCandidate.adjointData s.base (adjointPrefix s (baseData s m w))
  let df := AdjointShape.fieldData a p j
  let query : Tuple Tensor [Vec a.chart.parameters,R0,Vec 3] :=
    .cons (fun _ => 0) (.cons (scalar t) (.cons (vectorTensor y) .nil))
  have fieldInput : (adjointRowInput s j).eval (.cons (adjointPrefix s (baseData s m w)) .nil) =
      .cons df .nil := rfl
  have queryInput : (adjointQuery s m).eval env = query := by
    change Tuple.cons (F := Tensor) (a := Vec a.chart.parameters)
      (fun _ => ((0:ℤ):ℝ)) (.cons (scalar t) (.cons (vectorTensor y) .nil)) = _
    simp [query]
  have stage : (adjointValue s m j).eval env =
      (ProfileField.evaluate a.chart (a.members j)).eval (.cons df query) := by
    unfold adjointValue
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    rw [show (dataMap (adjointInput s) (SampleTests s m)).eval env =
      (adjointInput s).eval (.cons (baseData s m w) .nil) from dataMap_eval _ _ _,
      adjointInput_eval, fieldInput, queryInput]
    rfl
  rw [stage]
  let output := (ProfileField.evaluate a.chart (a.members j)).eval (.cons df query)
  change output = _
  rw [one output]
  congr 1
  funext u
  let i : Fin 3 := u 0
  have eta : vecCoord i = u := by funext a; exact Fin.cases rfl (fun j => Fin.elim0 j) a
  rw [← eta]
  exact AdjointEnclosure.adjoint_evaluate a p j agree t y i

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
