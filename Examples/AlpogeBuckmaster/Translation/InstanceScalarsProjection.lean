import Certificate.InstanceScalarsProjection
import Translation.InstanceScalars
import Auxiliary.AdjointEnclosurePack

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates RealNode ComplexNode
open InstanceData.Reduction (Layout)
open private removeMiddle from Certificate.InstanceScalarsProjection
open private flag flag_eq from Auxiliary.MemberData
open private gate selected from Auxiliary.AdjointEnclosurePack
open private one baseArgs_eval pull_mem from Translation.AppendBlock
open private pull dataMap from Certificate.AppendBlock
open private rootArgs_eval from Translation.InstanceDataReduction
open private shapeArgs_eval from Translation.CertificateScalarsCandidate
open private sampleChecks from Certificate.ActuatorEnergyCandidate
open private field_eval rows_eval from Translation.ActuatorEnergyCandidate
open private ActuatorEnergyCandidate.shapeInput_eval from Translation.ActuatorEnergyCandidate
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL

noncomputable section

private def middleData (a extra k : ℕ) (w : Tensor (CVec (a+extra+k))) : Tensor (CVec (a+k)) :=
  ((removeMiddle a extra k).eval (.cons w .nil)).get .here

private def index (a extra k : ℕ) (i : Fin (a+k)) : Fin (a+extra+k) :=
  ⟨if i.val < a then i.val else i.val+extra, by have hi := i.isLt; split <;> omega⟩

private theorem middleData_entry (w : Tensor (CVec (a+extra+k))) (i : Fin (a+k)) :
    middleData a extra k w (vecCoord i) = w (vecCoord (index a extra k i)) := by
  change (∑ u : Coord [a+extra+k], gate (u 0).val
    ((i.val : ℤ) + (1 - flag i.val a (a+k)) * extra) * w u) = _
  rw [flag_eq i.isLt (Nat.le_add_right _ _)]
  have address : (i.val : ℤ) + (1 - (if i.val < a then 1 else 0)) * extra =
      ((index a extra k i).val : ℤ) := by
    by_cases h : i.val < a <;> simp [index,h]
  rw [address]
  simpa only [zero_add] using selected w 0 (index a extra k i)

private theorem prefix_middle (w : Tensor (CVec (a+extra+k))) :
    AppendBlock.baseData k (middleData a extra k w) =
      AppendBlock.baseData extra (AppendBlock.baseData k w) := by
  funext o
  let i : Fin a := o 0
  have ho : vecCoord i = o := by funext j; exact Fin.cases rfl (fun l => Fin.elim0 l) j
  rw [← ho, AppendBlock.baseData_entry, middleData_entry, AppendBlock.baseData_entry,
    AppendBlock.baseData_entry]
  exact congrArg (fun j => w (vecCoord j)) (Fin.ext (ite_eq_left i.isLt))

private theorem suffix_middle (w : Tensor (CVec (a+extra+k))) :
    AppendBlock.blockData a (middleData a extra k w) = AppendBlock.blockData (a+extra) w := by
  funext o
  let i : Fin k := o 0
  have ho : vecCoord i = o := by funext j; exact Fin.cases rfl (fun l => Fin.elim0 l) j
  rw [← ho, AppendBlock.blockData_entry, middleData_entry, AppendBlock.blockData_entry]
  apply congrArg Complex.re
  apply congrArg (fun j => w (vecCoord j))
  apply Fin.ext
  change (if a+i.val < a then a+i.val else a+i.val+extra) = a+extra+i.val
  rw [ite_eq_right (by omega)]
  omega

private theorem secantPrefix_middle (w : Tensor (CVec (a+extra+k+8))) :
    AppendBlock.baseData 8 (middleData a extra (k+8) w) =
      middleData a extra k (AppendBlock.baseData 8 w) := by
  funext o
  let i : Fin (a+k) := o 0
  have ho : vecCoord i = o := by funext j; exact Fin.cases rfl (fun l => Fin.elim0 l) j
  rw [← ho, AppendBlock.baseData_entry, middleData_entry, middleData_entry, AppendBlock.baseData_entry]
  rfl

private theorem secantSuffix_middle (w : Tensor (CVec (a+extra+k+8))) :
    AppendBlock.blockData (a+k) (middleData a extra (k+8) w) = AppendBlock.blockData (a+extra+k) w := by
  funext o
  let i : Fin 8 := o 0
  have ho : vecCoord i = o := by funext j; exact Fin.cases rfl (fun l => Fin.elim0 l) j
  rw [← ho, AppendBlock.blockData_entry, middleData_entry, AppendBlock.blockData_entry]
  apply congrArg Complex.re
  apply congrArg (fun j => w (vecCoord j))
  apply Fin.ext
  change (if a+k+i.val < a then a+k+i.val else a+k+i.val+extra) = a+extra+k+i.val
  rw [ite_eq_right (by omega)]
  omega

def projectedData (s : Layout n width c e m) (w : Tensor (Data s)) : Tensor (ReductionScalars.Data s.base) :=
  ((projection s).eval (.cons w .nil)).get .here

theorem projection_eval (s : Layout n width c e m) (w : Tensor (Data s)) :
    (projection s).eval (.cons w .nil) = .cons (projectedData s w) .nil := one _

private abbrev capCount (s : Layout n width c e m) := ActuatorEnergyCandidate.arity (shape s)

def projectionIndex (s : Layout n width c e m) (i : Fin (ReductionScalars.Data s.base).shape.head!) :
    Fin (Data s).shape.head! :=
  index (ReductionScalars.width s.base)
    (InstanceData.ReductionView.appendedWidth s.base s.model width) (capCount s + 8) i

theorem projected_entry (s : Layout n width c e m) (w : Tensor (Data s))
    (i : Fin (ReductionScalars.Data s.base).shape.head!) :
    projectedData s w (vecCoord i) = w (vecCoord (projectionIndex s i)) :=
  middleData_entry (a := ReductionScalars.width s.base)
    (extra := InstanceData.ReductionView.appendedWidth s.base s.model width) (k := capCount s + 8) w i

private theorem projected_energy (s : Layout n width c e m) (w : Tensor (Data s)) :
    AppendBlock.baseData 8 (projectedData s w) = middleData (ReductionScalars.width s.base)
      (InstanceData.ReductionView.appendedWidth s.base s.model width) (capCount s) (AppendBlock.baseData 8 w) :=
  secantPrefix_middle w

theorem projected_base (s : Layout n width c e m) (w : Tensor (Data s)) :
    ReductionScalars.baseData s.base (projectedData s w) =
      InstanceData.Reduction.root s (AppendBlock.baseData (capCount s) (AppendBlock.baseData 8 w)) := by
  change AppendBlock.baseData (capCount s) (AppendBlock.baseData 8 (projectedData s w)) = _
  rw [projected_energy]
  exact prefix_middle (AppendBlock.baseData 8 w)

theorem projected_caps (s : Layout n width c e m) (w : Tensor (Data s)) :
    AppendBlock.blockData (ReductionScalars.width s.base) (AppendBlock.baseData 8 (projectedData s w)) =
      AppendBlock.blockData (baseWidth s) (AppendBlock.baseData 8 w) := by
  rw [projected_energy]
  exact suffix_middle (AppendBlock.baseData 8 w)

theorem projected_secants (s : Layout n width c e m) (w : Tensor (Data s)) :
    CertificateScalarsSecants.bounds (projectedData s w) = CertificateScalarsSecants.bounds w :=
  secantSuffix_middle w

theorem projected_shape (s : Layout n width c e m) (w : Tensor (Data s)) :
    ReductionScalars.shapeData s.base (projectedData s w) = rawShape s w := by
  rw [ReductionScalars.shapeData_eq, projected_base]
  unfold rawShape CertificateScalarsAssembly.shapeData ActuatorEnergyCandidate.shapeData
  rw [shapeInput_eval]
  rfl

theorem projected_radius (s : Layout n width c e m) (w : Tensor (Data s)) :
    let row := RowActuators.supportLayout (shape s)
    ActuatorSupport.supportRadius row
      (ShapeCandidate.baseData (shape s) (ReductionScalars.shapeData s.base (projectedData s w))) =
    ActuatorSupport.supportRadius row (ShapeCandidate.baseData (shape s) (rawShape s w)) :=
  congrArg (fun v => ActuatorSupport.supportRadius (RowActuators.supportLayout (shape s))
    (ShapeCandidate.baseData (shape s) v)) (projected_shape s w)

attribute [local irreducible] Region.Mem

section Energy

open ActuatorEnergyCandidate (arity supportLayout bound sampleArgs budgetArgs)

variable (t : RowActuators.Layout n)
  (f : TensorMap [CVec a] [ShapeCandidate.Data t]) (g : TensorMap [CVec b] [ShapeCandidate.Data t])
  (u : Tensor (ActuatorEnergyCandidate.Data t a)) (v : Tensor (ActuatorEnergyCandidate.Data t b))

private theorem heights_eval_eq (caps : AppendBlock.blockData a u = AppendBlock.blockData b v) :
    (AppendBlock.suffixMap a (arity t)).eval (.cons u .nil) =
      (AppendBlock.suffixMap b (arity t)).eval (.cons v .nil) := by
  rw [one ((AppendBlock.suffixMap a (arity t)).eval _),
    one ((AppendBlock.suffixMap b (arity t)).eval _)]
  exact congrArg (fun h => Tuple.cons h .nil) caps

private theorem radius_eval_eq
    (same : ActuatorEnergyCandidate.shapeData t f u = ActuatorEnergyCandidate.shapeData t g v) :
    ((supportLayout t f).radius.eval (.cons u .nil)) = ((supportLayout t g).radius.eval (.cons v .nil)) := by
  change (((ActuatorEnergyCandidate.shapeInput t f).pipeMaps (ShapeCandidate.baseInput t)).pipeMaps
      (RowActuators.supportLayout t).radius).eval (.cons u .nil) =
    (((ActuatorEnergyCandidate.shapeInput t g).pipeMaps (ShapeCandidate.baseInput t)).pipeMaps
      (RowActuators.supportLayout t).radius).eval (.cons v .nil)
  rw [TensorMap.pipeMaps_eval _ (RowActuators.supportLayout t).radius,
    TensorMap.pipeMaps_eval _ (RowActuators.supportLayout t).radius, rows_eval, rows_eval]
  rw [show ActuatorEnergyCandidate.rowData t f u = ActuatorEnergyCandidate.rowData t g v
    from congrArg (ShapeCandidate.baseData t) same]

private theorem bound_eval_eq
    (same : ActuatorEnergyCandidate.shapeData t f u = ActuatorEnergyCandidate.shapeData t g v) :
    (bound t f).eval (.cons u .nil) = (bound t g).eval (.cons v .nil) := by
  simp only [bound, ActuatorEnergy.boundInput, TensorMap.pipeMaps_eval,
    ActuatorEnergyCandidate.shapeInput_eval, same]

private theorem energy_budget_replay
    (same : ActuatorEnergyCandidate.shapeData t f u = ActuatorEnergyCandidate.shapeData t g v)
    (caps : AppendBlock.blockData a u = AppendBlock.blockData b v)
    (ε : Tensor R0) :
    (ActuatorEnergy.budgetCheck (supportLayout t f) (AppendBlock.suffixMap a (arity t)) (bound t f)).Mem
      u (.cons ε .nil) ↔
    (ActuatorEnergy.budgetCheck (supportLayout t g) (AppendBlock.suffixMap b (arity t)) (bound t g)).Mem
      v (.cons ε .nil) := by
  simp only [ActuatorEnergy.budgetCheck, Region.Mem, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change allPositive [[],[]] ((ActuatorEnergy.budget (arity t)).eval
      (((AppendBlock.suffixMap a (arity t)).eval (.cons u .nil)).append
      (((supportLayout t f).radius.eval (.cons u .nil)).append
      (((bound t f).eval (.cons u .nil)).append (.cons ε .nil))))) ↔
    allPositive [[],[]] ((ActuatorEnergy.budget (arity t)).eval
      (((AppendBlock.suffixMap b (arity t)).eval (.cons v .nil)).append
      (((supportLayout t g).radius.eval (.cons v .nil)).append
      (((bound t g).eval (.cons v .nil)).append (.cons ε .nil)))))
  rw [heights_eval_eq t u v caps, radius_eval_eq t f g u v same, bound_eval_eq t f g u v same]

private theorem energy_sample_replay
    (same : ActuatorEnergyCandidate.shapeData t f u = ActuatorEnergyCandidate.shapeData t g v)
    (caps : AppendBlock.blockData a u = AppendBlock.blockData b v)
    (i : Fin (arity t)) (ε τ : Tensor R0) (y : Tensor (Vec 3)) :
    (ActuatorEnergy.sampleCheck (supportLayout t f) (AppendBlock.suffixMap a (arity t)) i).Mem
      u (.cons ε (.cons τ (.cons y .nil))) ↔
    (ActuatorEnergy.sampleCheck (supportLayout t g) (AppendBlock.suffixMap b (arity t)) i).Mem
      v (.cons ε (.cons τ (.cons y .nil))) := by
  let c := (RowActuators.supportLayout t).chart i
  let rs := ((RowActuators.supportLayout t).members i).map ProfileField.CompactMember.rep
  let eval := ProfileField.evaluate c rs
  let cap : TensorMap [Vec (arity t)] [R0] := tensorMap [h] =>
    letTensor x : R0 := ShiftEnclosure.readAt h i.val;
    yieldTensors [x]
  let point : Tuple Tensor [Vec c.parameters,R0,Vec 3] := .cons (fun _ => 0) (.cons τ (.cons y .nil))
  let residual (field : Tuple Tensor [ProfileField.Data c rs]) (h : Tuple Tensor [Vec (arity t)]) :=
    allPositive [[]] (ActuatorEnergy.sample.eval
      ((eval.eval (field.append point)).append ((cap.eval h).append (.cons ε .nil))))
  simp only [ActuatorEnergy.sampleCheck, Region.Mem, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change residual (((supportLayout t f).field i).eval (.cons u .nil))
      ((AppendBlock.suffixMap a (arity t)).eval (.cons u .nil)) ↔
    residual (((supportLayout t g).field i).eval (.cons v .nil))
      ((AppendBlock.suffixMap b (arity t)).eval (.cons v .nil))
  rw [heights_eval_eq t u v caps, field_eval, field_eval,
    show ActuatorEnergyCandidate.rowData t f u = ActuatorEnergyCandidate.rowData t g v
      from congrArg (ShapeCandidate.baseData t) same]

private theorem energy_args_eval (xs : Tuple Tensor (ShapeCandidate.Tests t)) :
    (budgetArgs t a).eval (.cons u xs) = .cons u (.cons (xs.get .here) .nil) ∧
      (budgetArgs t b).eval (.cons v xs) = .cons v (.cons (xs.get .here) .nil) ∧
      ∃ (phase : Tensor R0) (point : Tensor (Vec 3)),
        (sampleArgs t a).eval (.cons u xs) = .cons u (.cons (xs.get .here) (.cons phase (.cons point .nil))) ∧
        (sampleArgs t b).eval (.cons v xs) = .cons v (.cons (xs.get .here) (.cons phase (.cons point .nil))) := by
  let out := (sampleArgs t a).eval (.cons u xs)
  let phase := out.get (.next (.next .here))
  let point := out.get (.next (.next (.next .here)))
  refine ⟨?_, ?_, phase, point, ?_, ?_⟩
  · simp only [budgetArgs, withInputs, inputRefs, liftRefs, TensorMap.eval, selectTensors, Tuple.get]
  · simp only [budgetArgs, withInputs, inputRefs, liftRefs, TensorMap.eval, selectTensors, Tuple.get]
  · simp only [phase, point, out, sampleArgs, withInputs, inputRefs, liftRefs, withBound, TensorMap.eval,
      selectTensors, Tuple.get]
  · simp only [phase, point, out, sampleArgs, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
      TensorMap.eval, Step.eval, selectTensors, Tuple.get]

private theorem energy_replay
    (same : ActuatorEnergyCandidate.shapeData t f u = ActuatorEnergyCandidate.shapeData t g v)
    (caps : AppendBlock.blockData a u = AppendBlock.blockData b v) (xs : Tuple Tensor (ShapeCandidate.Tests t)) :
    (sampleChecks t f).Mem u xs ↔ (sampleChecks t g).Mem v xs := by
  obtain ⟨budgetLeft, budgetRight, phase, y, sampleLeft, sampleRight⟩ := energy_args_eval t u v xs
  have point (i : Fin (arity t)) :
      (pull (sampleArgs t a) (ActuatorEnergy.sampleCheck (supportLayout t f)
        (AppendBlock.suffixMap a (arity t)) i)).Mem u xs ↔
      (pull (sampleArgs t b) (ActuatorEnergy.sampleCheck (supportLayout t g)
        (AppendBlock.suffixMap b (arity t)) i)).Mem v xs :=
    (pull_mem _ _ _ _ _ _ sampleLeft).trans
      ((energy_sample_replay t f g u v same caps i (xs.get .here) phase y).trans
        (pull_mem _ _ _ _ _ _ sampleRight).symm)
  have terminal :
      (pull (budgetArgs t a) (ActuatorEnergy.budgetCheck (supportLayout t f)
        (AppendBlock.suffixMap a (arity t)) (bound t f))).Mem u xs ↔
      (pull (budgetArgs t b) (ActuatorEnergy.budgetCheck (supportLayout t g)
        (AppendBlock.suffixMap b (arity t)) (bound t g))).Mem v xs :=
    (pull_mem _ _ _ _ _ _ budgetLeft).trans
      ((energy_budget_replay t f g u v same caps (xs.get .here)).trans
        (pull_mem _ _ _ _ _ _ budgetRight).symm)
  unfold sampleChecks
  generalize List.finRange (arity t) = ids
  induction ids with
  | nil => exact terminal
  | cons i rest ih => simpa only [List.foldr_cons, Region.inter_mem] using and_congr (point i) ih

end Energy

private theorem prefix_mem (r : Region (CVec a) T) (w : Tensor (CVec (a+b))) (xs : Tuple Tensor T) :
    (pull (AppendBlock.baseArgs a b T) r).Mem w xs ↔ r.Mem (AppendBlock.baseData b w) xs :=
  pull_mem _ _ _ _ _ _ (baseArgs_eval w xs)

private theorem secants_replay
    (t : RowActuators.Layout n) (f : TensorMap [CVec a] [ShapeCandidate.Data t])
    (g : TensorMap [CVec b] [ShapeCandidate.Data t])
    (u : Tensor (CertificateScalarsAssembly.Data t a)) (v : Tensor (CertificateScalarsAssembly.Data t b))
    (same : CertificateScalarsAssembly.shapeData t f u = CertificateScalarsAssembly.shapeData t g v)
    (bounds : CertificateScalarsSecants.bounds u = CertificateScalarsSecants.bounds v)
    (xs : Tuple Tensor (ShapeCandidate.Tests t)) :
    (Nontriviality.blockCheck t.rowShift.shift
      (CertificateScalarsSecants.project t (ActuatorEnergyCandidate.shapeInput t f))).Mem u xs ↔
    (Nontriviality.blockCheck t.rowShift.shift
      (CertificateScalarsSecants.project t (ActuatorEnergyCandidate.shapeInput t g))).Mem v xs := by
  have replay :
      (CertificateScalarsSecants.project t (ActuatorEnergyCandidate.shapeInput t f)).eval (.cons u xs) =
      (CertificateScalarsSecants.project t (ActuatorEnergyCandidate.shapeInput t g)).eval (.cons v xs) := by
    let k := ActuatorEnergyCandidate.arity t
    let origin := ActuatorEnergyCandidate.shapeInput t f
    let target := ActuatorEnergyCandidate.shapeInput t g
    let shift := (ShapeCandidate.shiftInput t).eval
    simp only [CertificateScalarsSecants.project, dataMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    cases xs with | cons ε xs =>
    cases xs with | cons r xs =>
    cases xs with | cons z xs =>
    cases xs with | cons χ xs =>
    cases xs with | cons q xs =>
    cases xs with | cons τ xs =>
    cases xs with | cons y xs =>
    cases xs with | cons h xs =>
    cases xs
    let query := Tuple.cons (a := R0) ε (.cons q (.cons τ (.cons y (.cons h .nil))))
    change ((AppendBlock.suffixMap (a+k) 8).eval (.cons u .nil)).append
        ((shift (origin.eval ((AppendBlock.prefixMap (a+k) 8).eval (.cons u .nil)))).append query) =
      ((AppendBlock.suffixMap (b+k) 8).eval (.cons v .nil)).append
        ((shift (target.eval ((AppendBlock.prefixMap (b+k) 8).eval (.cons v .nil)))).append query)
    rw [one ((AppendBlock.suffixMap (a+k) 8).eval _), one ((AppendBlock.suffixMap (b+k) 8).eval _),
      one ((AppendBlock.prefixMap (a+k) 8).eval _), one ((AppendBlock.prefixMap (b+k) 8).eval _)]
    change (Tuple.cons (CertificateScalarsSecants.bounds u) .nil).append
        ((shift (origin.eval (.cons (AppendBlock.baseData 8 u) .nil))).append query) =
      (Tuple.cons (CertificateScalarsSecants.bounds v) .nil).append
        ((shift (target.eval (.cons (AppendBlock.baseData 8 v) .nil))).append query)
    dsimp only [origin, target]
    rw [ActuatorEnergyCandidate.shapeInput_eval, ActuatorEnergyCandidate.shapeInput_eval, bounds]
    change _ = (Tuple.cons (CertificateScalarsSecants.bounds v) .nil).append
      ((shift (.cons (CertificateScalarsAssembly.shapeData t g v) .nil)).append query)
    rw [← same]
    rfl
  simp only [Nontriviality.blockCheck, Region.inter_mem]
  simp only [Region.Mem, TensorMap.pipeMaps_eval, replay]

private theorem projected_pass (s : Layout n width c e m) (w : (certificate s).witness)
    (xs : Tuple Tensor (ReductionScalars.Tests s.base))
    (hp : (ReductionScalars.certificate s.base).premise.Mem (projectedData s w.val) xs) :
    (ReductionScalars.certificate s.base).conclusion.Mem (projectedData s w.val) xs := by
  let v := projectedData s w.val
  change (ReductionScalars.certificate s.base).premise.Mem v xs at hp
  change (ReductionScalars.certificate s.base).conclusion.Mem v xs
  let t := shape s
  let u := AppendBlock.baseData 8 w.val
  let u' := AppendBlock.baseData 8 v
  let root := AppendBlock.baseData (capCount s) u
  let root' := ReductionScalars.baseData s.base v
  have root_eq : root' = InstanceData.Reduction.root s root := projected_base s w.val
  have shape_eq : rawShape s w.val = ReductionScalars.shapeData s.base v := (projected_shape s w.val).symm
  have rootPremise : (ReductionAdjoint.certificate s.base).premise.Mem root' xs := by
    simp only [ReductionScalars.certificate, CertificateScalarsAssembly.certificate,
      CertificateScalarsAssembly.energyCertificate, CertificateScalarsSecants.extend,
      ActuatorEnergyCandidate.extend, CertificateScalarsCandidate.extend, prefix_mem] at hp
    exact hp
  rw [root_eq] at rootPremise
  have sourceRootPremise : (InstanceData.Reduction.certificate s).premise.Mem root xs :=
    (pull_mem _ _ _ _ _ _ (rootArgs_eval s root xs)).mpr rootPremise
  have sourcePremise : (certificate s).premise.Mem w.val xs := by
    simp only [certificate, CertificateScalarsAssembly.certificate, CertificateScalarsAssembly.energyCertificate,
      CertificateScalarsSecants.extend, ActuatorEnergyCandidate.extend, CertificateScalarsCandidate.extend,
      prefix_mem]
    exact sourceRootPremise
  have pass := w.property xs sourcePremise
  simp only [certificate, CertificateScalarsAssembly.certificate, CertificateScalarsAssembly.energyCertificate,
      CertificateScalarsSecants.extend, ActuatorEnergyCandidate.extend, CertificateScalarsCandidate.extend,
      prefix_mem, Region.inter_mem] at pass
  simp only [ReductionScalars.certificate, CertificateScalarsAssembly.certificate,
      CertificateScalarsAssembly.energyCertificate, CertificateScalarsSecants.extend,
      ActuatorEnergyCandidate.extend, CertificateScalarsCandidate.extend, prefix_mem, Region.inter_mem]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · have main : (InstanceData.Reduction.certificate s).conclusion.Mem root xs := pass.1.1.1
    simp only [InstanceData.Reduction.certificate] at main
    change (ReductionAdjoint.certificate s.base).conclusion.Mem root' xs
    rw [root_eq]
    exact (pull_mem _ _ _ _ _ _ (rootArgs_eval s root xs)).mp
      ((Region.inter_mem _ _ _ _).mp main).1
  · have old := shapeArgs_eval t (shapeInput s) root xs
    have new := shapeArgs_eval t (ReductionScalars.shapeInput s.base) root' xs
    have h := (pull_mem _ _ _ _ _ _ old).mp pass.1.1.2
    apply (pull_mem _ _ _ _ _ _ new).mpr
    let extra := (CertificateScalars.twistCheck t).inter (CertificateScalars.periodCheck t)
    change extra.Mem (rawShape s w.val) xs at h
    change extra.Mem (ReductionScalars.shapeData s.base v) xs
    exact shape_eq ▸ h
  · exact (energy_replay t (shapeInput s) (ReductionScalars.shapeInput s.base) u u'
      shape_eq (projected_caps s w.val).symm xs).mp pass.1.2
  · exact (secants_replay t (shapeInput s) (ReductionScalars.shapeInput s.base) w.val v
      shape_eq (projected_secants s w.val).symm xs).mp pass.2

/-- Replay the existing scalar extension using its original test tuple and unchanged scalar operands. -/
def projectedWitness (s : Layout n width c e m) (w : (certificate s).witness) :
    (ReductionScalars.certificate s.base).witness :=
  ⟨projectedData s w.val, projected_pass s w⟩

end
end AlpogeBuckmaster.Translation.InstanceScalars
