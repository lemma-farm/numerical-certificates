import Auxiliary.OffsetEnclosurePairs
import Translation.OffsetEnclosureEntry
import Translation.OffsetPairingIntegrability
import Auxiliary.CellMesh

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode MeasureTheory Breakdown
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open ShiftEnclosure (vectorTensor)
open private one baseArgs_eval pull_mem from Translation.AppendBlock
open private reductionPremise from Translation.OffsetEnclosureCandidate
open private fieldView pairingKernel pairingCostKernel budgetReady from Certificate.OffsetEnclosurePairs
open private scalarPositive_iff from Translation.Offset
open private member_of_fold from Auxiliary.CellMesh
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions from NumericalCertificates.Real
noncomputable section

attribute [local irreducible] Region.Mem

def withoutPairs (s : Layout n) (m : ℕ) (field : Coefficient (count s) → TensorMap (FieldInputs s) [Vec 3])
    (w : (withPairs s m field).witness) : (candidate s m).witness :=
  ⟨w.val, fun xs hp => ((Region.inter_mem _ _ _ _).1 (w.property xs hp)).1⟩

private theorem pair_pass (s : Layout n) (m : ℕ) (field : Coefficient (count s) → TensorMap (FieldInputs s) [Vec 3])
    (w : (withPairs s m field).witness) (j : Fin (count s)) (a : Coefficient (count s))
    (hj : (shiftLayout s).adjoint j = true) (ha : a ∈ coefficientRows (count s))
    (ε t : ℝ) (y : Space) (he : 0 < ε) :
    (pairingPointCheck s m j a (field a)).Mem w.val (testArgs s ε t 0 y) ∧
      (pairingCostCheck s m j a).Mem w.val (testArgs s ε t 0 y) := by
  let xs := testArgs s ε t 0 y
  have args := baseArgs_eval (a := baseWidth s) (b := blockWidth (count s) m) w.val xs
  have pre : (withPairs s m field).premise.Mem w.val xs :=
    (pull_mem _ _ _ _ _ _ args).2 (reductionPremise s (baseData s m w.val) xs (fun _ => he))
  let row := (pairingPointCheck s m j a (field a)).inter (pairingCostCheck s m j a)
  have mem : row ∈ pairChecks s m field := List.mem_flatMap.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
  have pass := ((Region.inter_mem _ _ _ _).1 (w.property xs pre)).2
  exact (Region.inter_mem _ _ _ _).1 (member_of_fold _ _ w.val xs pass row mem)

def coefficientAt (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (field : TensorMap (FieldInputs s) [Vec 3]) (t : ℝ) (y : Space) : Space :=
  DefectFields.asSpace ((field.eval (.cons w (.cons (fun _ => 0) (.cons (scalar t) (.cons (vectorTensor y) .nil))))).get .here)

def sampledAdjoint (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) (j : Fin (count s)) :
    ℝ → Space → Space :=
  shapeInfoField (adjoints s w).params ((adjoints s w).field j)

private theorem fieldView_eval (s : Layout n) (m : ℕ) (w : Tensor (Data s m))
    (f : TensorMap (FieldInputs s) [Vec 3]) (ε t : ℝ) (y : Space) :
    (fieldView s m f).eval (sampled s m w ε t 0 y) =
      .cons (vectorTensor (coefficientAt s (baseData s m w) f t y)) .nil := by
  rw [fieldView, TensorMap.pipeMaps_eval]
  let vals := f.eval (.cons (baseData s m w) (.cons (fun _ => 0) (.cons (scalar t) (.cons (vectorTensor y) .nil))))
  change vals = _
  rw [one vals]
  congr 1
  exact (vectorTensor_asSpace (vals.get .here)).symm

private theorem sampledFrameCoefficient_eval (s : Layout n) (m : ℕ) (w : Tensor (Data s m))
    (j : Fin (count s)) (a : Coefficient (count s)) (ε t : ℝ) (y : Space) :
    ((frameCoefficient s m j a).eval (sampled s m w ε t 0 y)) =
      .cons (scalar (frameTerm s (baseData s m w) j a)) .nil :=
  (one _).trans (congrArg (fun v => Tuple.cons v .nil)
    (funext (frameCoefficient_eval s m w j a ε t 0 y)))

private theorem pairingKernel_eval (c : Tensor (CellIntegral.Coeff m)) (f g : Tensor (Vec 3))
    (p b e r t ε : ℝ) :
    ((pairingKernel m).eval (.cons f (.cons g (.cons c (.cons (scalar p) (.cons (scalar b)
      (.cons (scalar e) (.cons (scalar r) (.cons (scalar t) (.cons (scalar ε) .nil)))))))))).get
        .here scalarCoord = pairingAt c t f g e ε := by
  unfold pairingKernel pairingAt
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval,
    TensorMap.pipeMaps_eval, one ((CellIntegral.value m).eval (.cons c (.cons (scalar t) .nil)))]
  rfl

private theorem budgetReady_eval (moment : Tensor R0) (frame p b e r ε : ℝ) :
    budgetReady.eval (.cons moment (.cons (scalar frame) (.cons (scalar p) (.cons (scalar b)
      (.cons (scalar e) (.cons (scalar r) (.cons (scalar ε) .nil))))))) =
    .cons (scalar r) (.cons moment (.cons (scalar (frame-p)) (.cons (scalar e)
      (.cons (scalar b) (.cons (scalar ε) .nil))))) := by
  unfold budgetReady
  simp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, sumPositions, selectTensors, Tuple.get]
  simp [Coord]
  rfl

private theorem pairingCostKernel_eval (c : Tensor (CellIntegral.Coeff m)) (frame p b e r t ε : ℝ) :
    ((pairingCostKernel m).eval (.cons (scalar frame) (.cons c (.cons (scalar p) (.cons (scalar b)
      (.cons (scalar e) (.cons (scalar r) (.cons (scalar t) (.cons (scalar ε) .nil))))))))).get
        .here scalarCoord = pairingCost c r (frame - p) e b ε := by
  unfold pairingCostKernel pairingCost
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval]
  let moment := (CellIntegral.moment m).eval (.cons c .nil)
  let more : Tuple Tensor [R0,R0,R0,R0,R0,R0] :=
    .cons (scalar frame) (.cons (scalar p) (.cons (scalar b) (.cons (scalar e)
      (.cons (scalar r) (.cons (scalar ε) .nil)))))
  change (pairBudget.eval (budgetReady.eval (moment.append more))).get .here scalarCoord = _
  rw [one moment]
  change (pairBudget.eval (budgetReady.eval (.cons (moment.get .here) more))).get .here scalarCoord = _
  rw [show budgetReady.eval (.cons (moment.get .here) more) = _
    from budgetReady_eval (moment.get .here) frame p b e r ε]

private theorem pairingCostKernel_positive (c : Tensor (CellIntegral.Coeff m)) (frame p b e r t ε : ℝ)
    {v : Tuple Tensor [R0]}
    (hv : v = (pairingCostKernel m).eval (.cons (scalar frame) (.cons c (.cons (scalar p)
      (.cons (scalar b) (.cons (scalar e) (.cons (scalar r) (.cons (scalar t) (.cons (scalar ε) .nil)))))))))
    (h : allPositive [[]] v) : 0 < pairingCost c r (frame-p) e b ε := by
  have positive := (scalarPositive_iff v).1 h scalarCoord
  rw [hv, pairingCostKernel_eval] at positive
  exact positive

attribute [local irreducible] allPositive TensorMap.eval pairingCostKernel

set_option maxHeartbeats 1000000 in
private theorem pair_point (s : Layout n) (m : ℕ)
    (field : Coefficient (count s) → TensorMap (FieldInputs s) [Vec 3])
    (w : (withPairs s m field).witness) (j : Fin (count s)) (a : Coefficient (count s))
    (hj : (shiftLayout s).adjoint j = true) (ha : a ∈ coefficientRows (count s))
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (f : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs f.val)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (y : Space)
    (hy : y ∈ Metric.closedBall (0 : Space) (profile s (baseData s m w.val)).matchRadius)
    (ε : ℝ) (he : 0 < ε) :
    0 < pairingAt (pairingPolynomial s m w.val j a) t
        (vectorTensor (coefficientAt s (baseData s m w.val) (field a) t y))
        (vectorTensor (sampledAdjoint s (baseData s m w.val) j t y)) (pairingValue s m w.val j a 2) ε := by
  let base := withoutPairs s m field w
  have radius : 0 < (profile s (baseData s m w.val)).matchRadius := radius_positive s m base
  have agrees : ProfileField.AgreesWithPaper (adjointLayout s).chart ((adjointLayout s).members j)
      (AdjointShape.fieldData (adjointLayout s)
        (AdjointCandidate.adjointData s.base (adjointPrefix s (baseData s m w.val))) j) :=
    adjointAgreement s m base j hj agree
  have inside : ‖y‖ ≤ (profile s (baseData s m w.val)).matchRadius := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have test := (pair_pass s m field w j a hj ha ε t y he).1
  unfold pairingPointCheck Region.Mem at test
  rw [TensorMap.pipeMaps_eval, sample_eval, TensorMap.pipeMaps_eval,
    ballSample_of_mem s m w.val ε t 0 y radius inside ht.1.le ht.2.le] at test
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, fieldView_eval,
    adjointValue_eval s m w.val j agrees, pairingRow_eval, pairingGeometry_eval, Tuple.append] at test
  simpa only [pairingKernel_eval, sampledAdjoint, Scalar] using (scalarPositive_iff _).1 test scalarCoord

set_option maxHeartbeats 1000000 in
private theorem pair_cost (s : Layout n) (m : ℕ)
    (field : Coefficient (count s) → TensorMap (FieldInputs s) [Vec 3])
    (w : (withPairs s m field).witness) (j : Fin (count s)) (a : Coefficient (count s))
    (hj : (shiftLayout s).adjoint j = true) (ha : a ∈ coefficientRows (count s)) (ε : ℝ) (he : 0 < ε) :
    0 < pairingCost (pairingPolynomial s m w.val j a) (profile s (baseData s m w.val)).matchRadius
      (frameTerm s (baseData s m w.val) j a - pairingValue s m w.val j a 0)
      (pairingValue s m w.val j a 2) (pairingValue s m w.val j a 1) ε := by
  have test := (pair_pass s m field w j a hj ha ε 0 0 he).2
  unfold pairingCostCheck Region.Mem at test
  rw [TensorMap.pipeMaps_eval, sample_eval, TensorMap.pipeMaps_eval,
    TensorMap.pairMaps_eval, TensorMap.pairMaps_eval,
    sampledFrameCoefficient_eval, pairingRow_eval, pairingGeometry_eval] at test
  let c := pairingPolynomial s m w.val j a
  let e := pairingValue s m w.val j a 2
  let r := (profile s (baseData s m w.val)).matchRadius
  let p := pairingValue s m w.val j a 0
  let b := pairingValue s m w.val j a 1
  let f := frameTerm s (baseData s m w.val) j a
  let args : Tuple Tensor [R0,CellIntegral.Coeff m,R0,R0,R0,R0,R0,R0] :=
    .cons (scalar f) (.cons c (.cons (scalar p) (.cons (scalar b) (.cons (scalar e)
      (.cons (scalar r) (.cons (scalar 0) (.cons (scalar ε) .nil)))))))
  change allPositive [[]] ((pairingCostKernel m).eval args) at test
  exact pairingCostKernel_positive c f p b e r 0 ε (v := (pairingCostKernel m).eval args) rfl test

/-- The model and both residuals are read from the packed witness. Joint
measurability of the sampled density supplies its integration conditions. -/
def pairingChecks_of_witness (s : Layout n) (m : ℕ)
    (field : Coefficient (count s) → TensorMap (FieldInputs s) [Vec 3])
    (w : (withPairs s m field).witness) (j : Fin (count s)) (a : Coefficient (count s))
    (hj : (shiftLayout s).adjoint j = true) (ha : a ∈ coefficientRows (count s))
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (f : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs f.val)
    (meas : Measurable fun z : ℝ × Space =>
      inner ℝ (coefficientAt s (baseData s m w.val) (field a) z.1 z.2)
        (sampledAdjoint s (baseData s m w.val) j z.1 z.2)) :
    PairingChecks m (profile s (baseData s m w.val)).matchRadius
      (frameTerm s (baseData s m w.val) j a - pairingValue s m w.val j a 0)
      (pairingValue s m w.val j a 1) (coefficientAt s (baseData s m w.val) (field a))
      (sampledAdjoint s (baseData s m w.val) j) :=
  PairingChecks.of_measurable (pairingPolynomial s m w.val j a) (pairingValue s m w.val j a 2) meas
    (pair_point s m field w j a hj ha agree) (pair_cost s m field w j a hj ha)

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
