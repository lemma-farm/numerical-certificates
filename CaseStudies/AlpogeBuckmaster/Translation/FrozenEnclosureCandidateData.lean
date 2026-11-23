import Auxiliary.FrozenEnclosureJoin
import Auxiliary.FrozenEnclosureSamples
import Translation.AppendBlock

namespace AlpogeBuckmaster.Translation.FrozenEnclosureCandidate
open NumericalCertificates RealNode ComplexNode
open InstantiationCandidate (Layout Tests)
open private pull from Certificate.AppendBlock
open private baseArgs_eval pull_mem select_lift select_all from Translation.AppendBlock
open private inputRefs liftRefs from NumericalCertificates.DSL

noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s a)) : Tensor (CVec a) :=
  AppendBlock.baseData (blockWidth s) w

def shiftData (s : Layout n) (view : TensorMap [CVec a] [ShiftEnclosure.Data (shiftLayout s)])
    (w : Tensor (Data s a)) : Tensor (ShiftEnclosure.Data (shiftLayout s)) :=
  (view.eval (.cons (baseData s w) .nil)).get .here

def blockData (s : Layout n) (w : Tensor (Data s a)) : Tensor (Vec (blockWidth s)) :=
  AppendBlock.blockData a w

def frozenData (s : Layout n) (view : TensorMap [CVec a] [ShiftEnclosure.Data (shiftLayout s)])
    (w : Tensor (Data s a)) : Tensor (FrozenEnclosure.Data (shiftLayout s)) :=
  ((join (FrozenEnclosure.shiftWidth (shiftLayout s)) (blockWidth s)
    (FrozenEnclosure.Data (shiftLayout s)).shape.head!).eval (.cons (shiftData s view w)
      (.cons (blockData s w) .nil))).get .here

theorem frozen_shiftPrefix (s : Layout n) (view : TensorMap [CVec a] [ShiftEnclosure.Data (shiftLayout s)])
    (w : Tensor (Data s a)) : FrozenEnclosure.shiftPrefix (shiftLayout s) (frozenData s view w) =
      shiftData s view w := by
  let layout := shiftLayout s
  have fits' : FrozenEnclosure.shiftWidth layout ≤ FrozenEnclosure.heightOffset layout + (layout.shells+2) := by
    change FrozenEnclosure.shiftWidth layout ≤ FrozenEnclosure.shiftWidth layout + 2 + (layout.shells+2)
    omega
  have fits : FrozenEnclosure.shiftWidth layout ≤ (FrozenEnclosure.Data layout).shape.head! := fits'
  have entry (i : Fin (FrozenEnclosure.shiftWidth layout)) :
      FrozenEnclosure.shiftPrefix layout (frozenData s view w) (vecCoord i) =
        frozenData s view w (vecCoord (i.castLE fits)) := by
    calc
      _ = ShiftEnclosure.packedEntry (frozenData s view w) 0 i.val :=
        ShiftEnclosure.slice_packedEntry (.here : Slot [FrozenEnclosure.Data layout] _)
          (.cons (frozenData s view w) .nil) 0 (by simpa only [Nat.zero_add] using fits') i
      _ = _ := by
        unfold ShiftEnclosure.packedEntry
        simp only [Nat.zero_add]
        have hi : i.val < FrozenEnclosure.heightOffset layout + (layout.shells+2) := i.isLt.trans_le fits'
        rw [dite_eq_left hi]
        rfl
  funext o
  let i : Fin (FrozenEnclosure.shiftWidth layout) := o 0
  have eta : vecCoord i = o := by
    funext j
    exact Fin.cases rfl (fun k => Fin.elim0 k) j
  calc
    _ = FrozenEnclosure.shiftPrefix layout (frozenData s view w) (vecCoord i) := congrArg _ eta.symm
    _ = frozenData s view w (vecCoord (i.castLE fits)) := entry i
    _ = shiftData s view w (vecCoord i) := join_prefix _ _ _ fits (shiftData s view w) (blockData s w) i
    _ = _ := congrArg _ eta

private theorem singleton_eq (a : Tuple Tensor [P]) : a = .cons (a.get .here) .nil := by
  cases a with | cons h tail => cases tail; rfl

private theorem frozenView_eval (s : Layout n) (view : TensorMap [CVec a] [ShiftEnclosure.Data (shiftLayout s)])
    (w : Tensor (Data s a)) :
    (frozenView s view).eval (.cons w .nil) = .cons (frozenData s view w) .nil := by
  rw [frozenView]
  erw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval,
    singleton_eq ((AppendBlock.prefixMap a (blockWidth s)).eval (.cons w .nil))]
  have shift : view.eval (.cons (baseData s w) .nil) = .cons (shiftData s view w) .nil :=
    singleton_eq _
  have suffix : (AppendBlock.suffixMap a (blockWidth s)).eval (.cons w .nil) =
      .cons (blockData s w) .nil := singleton_eq _
  change ((join _ _ _).eval ((view.eval (.cons (baseData s w) .nil)).append
    ((AppendBlock.suffixMap a (blockWidth s)).eval (.cons w .nil)))) = _
  erw [shift, suffix]
  exact singleton_eq _

private theorem frozenArgs_eval (s : Layout n) (view : TensorMap [CVec a] [ShiftEnclosure.Data (shiftLayout s)])
    (w : Tensor (Data s a)) (xs : Tuple Tensor (Tests s)) :
    (frozenArgs s view).eval (.cons w xs) = .cons (frozenData s view w) ((samples s).eval xs) := by
  simp only [frozenArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((frozenView s view).eval (.cons w .nil)).append
    ((samples s).eval (selectTensors (.cons w xs) (liftRefs _ (inputRefs _)))) = _
  rw [select_lift, select_all, frozenView_eval]
  rfl

def liftTests (s : Layout n) : Tuple Tensor FrozenEnclosure.Tests → Tuple Tensor (Tests s)
  | .cons ε (.cons σ (.cons y (.cons h .nil))) =>
    .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons σ (.cons y (.cons h .nil)))))))

private theorem samples_lift (s : Layout n) (xs : Tuple Tensor FrozenEnclosure.Tests) :
    (samples s).eval (liftTests s xs) = xs := by
  cases xs with | cons ε xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs with | cons h xs =>
  cases xs
  rfl

private theorem lift_slack (s : Layout n) (xs : Tuple Tensor FrozenEnclosure.Tests) :
    (liftTests s xs).get .here = xs.get .here := by
  cases xs with | cons ε xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs with | cons h xs =>
  cases xs
  rfl

attribute [local irreducible] Region.Mem

def baseWitness (s : Layout n) (base : Certificate (CVec a) (Tests s))
    (view : TensorMap [CVec a] [ShiftEnclosure.Data (shiftLayout s)]) (w : (extend s base view).witness) :
    base.witness := by
  refine ⟨baseData s w.val, fun xs hp => ?_⟩
  have args := baseArgs_eval (a := a) (b := blockWidth s) w.val xs
  have pass := w.property xs ((pull_mem _ _ _ _ _ _ args).mpr hp)
  simp only [extend, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ args).mp pass.1

/-- The extended certificate supplies every raw frozen test once each
positive-slack test is admissible for the original candidate. -/
def frozenWitness (s : Layout n) (base : Certificate (CVec a) (Tests s))
    (view : TensorMap [CVec a] [ShiftEnclosure.Data (shiftLayout s)]) (w : (extend s base view).witness)
    (admitTest : ∀ xs : Tuple Tensor (Tests s), (∀ o : Coord [], 0 < xs.get .here o) →
      base.premise.Mem (baseData s w.val) xs) :
    (FrozenEnclosure.certificate (shiftLayout s)).witness := by
  refine ⟨frozenData s view w.val, fun xs h => ?_⟩
  let tests := liftTests s xs
  have slack (o : Coord []) : 0 < tests.get .here o := by
    rw [show tests.get .here = xs.get .here from lift_slack s xs]
    cases xs with | cons ε xs =>
    cases xs with | cons σ xs =>
    cases xs with | cons y xs =>
    cases xs with | cons h xs =>
    cases xs
    unfold FrozenEnclosure.certificate Region.Mem at h
    exact h.1 o
  have hp := admitTest tests slack
  have args := baseArgs_eval (a := a) (b := blockWidth s) w.val tests
  have pass := w.property tests ((pull_mem _ _ _ _ _ _ args).mpr hp)
  simp only [extend, Region.inter_mem] at pass
  have checked := frozenArgs_eval s view w.val tests
  rw [samples_lift s xs] at checked
  exact (pull_mem _ _ _ _ _ _ checked).mp pass.2

end
end AlpogeBuckmaster.Translation.FrozenEnclosureCandidate
