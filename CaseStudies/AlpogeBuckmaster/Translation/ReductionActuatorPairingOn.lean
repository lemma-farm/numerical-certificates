import Translation.ReductionActuatorPairing
import Auxiliary.AdjointEnclosurePack

namespace AlpogeBuckmaster.Translation.ReductionActuatorPairing
open NumericalCertificates RealNode ComplexNode
open private dataMap pull from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL
open private one baseArgs_eval pull_mem select_lift select_all from Translation.AppendBlock

noncomputable section

def parentData (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (ParentData s m a)) : Tensor (CVec a) :=
  AppendBlock.baseData (blockWidth s m) w

def viewedBase (s : ReductionAdjoint.Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionAdjoint.Data s]) (w : Tensor (ParentData s m a)) :
    Tensor (ReductionAdjoint.Data s) :=
  (view.eval (.cons (parentData s m w) .nil)).get .here

def pairingData (s : ReductionAdjoint.Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionAdjoint.Data s]) (w : Tensor (ParentData s m a)) : Tensor (Data s m) :=
  AdjointEnclosure.packData (viewedBase s m view w) (AppendBlock.blockData a w)

theorem pairingData_base (s : ReductionAdjoint.Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionAdjoint.Data s]) (w : Tensor (ParentData s m a)) :
    baseData s m (pairingData s m view w) = viewedBase s m view w :=
  AdjointEnclosure.pack_prefix _ _

theorem pairingData_block (s : ReductionAdjoint.Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionAdjoint.Data s]) (w : Tensor (ParentData s m a)) :
    packedBlock s m (pairingData s m view w) = AppendBlock.blockData a w :=
  AdjointEnclosure.pack_suffix _ _

private theorem pairingInput_eval (s : ReductionAdjoint.Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionAdjoint.Data s]) (w : Tensor (ParentData s m a)) :
    (pairingInput s m view).eval (.cons w .nil) = .cons (pairingData s m view w) .nil := by
  rw [pairingInput]
  erw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  have head : (AppendBlock.prefixMap a (blockWidth s m)).eval (.cons w .nil) =
      .cons (parentData s m w) .nil := one _
  have side : view.eval (.cons (parentData s m w) .nil) =
      .cons (viewedBase s m view w) .nil := one _
  have suffix : (AppendBlock.suffixMap a (blockWidth s m)).eval (.cons w .nil) =
      .cons (AppendBlock.blockData a w) .nil := one _
  rw [head, side, suffix]
  exact AdjointEnclosure.pack_eval _ _

private theorem pairingArgs_eval (s : ReductionAdjoint.Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionAdjoint.Data s]) (w : Tensor (ParentData s m a))
    (xs : Tuple Tensor (Tests s)) :
    (pairingArgs s m view).eval (.cons w xs) = .cons (pairingData s m view w) xs := by
  simp only [pairingArgs, dataMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((pairingInput s m view).eval (.cons w .nil)).append
    (selectTensors (.cons w xs) (liftRefs _ (inputRefs _))) = _
  rw [pairingInput_eval, select_lift, select_all]
  rfl

attribute [local irreducible] Region.Mem

/-- The parent retains every premise and conclusion under the ordinary prefix projection. -/
def parentWitness (s : ReductionAdjoint.Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionAdjoint.Data s]) (base : Certificate (CVec a) (Tests s))
    (w : (extendOn s m view base).witness) : base.witness :=
  ⟨parentData s m w.val, fun xs hp => by
    have args := baseArgs_eval (a := a) (b := blockWidth s m) w.val xs
    have pre : (extendOn s m view base).premise.Mem w.val xs := (pull_mem _ _ _ _ _ _ args).mpr hp
    exact (pull_mem _ _ _ _ _ _ args).mp ((Region.inter_mem _ _ _ _).mp (w.property xs pre)).1⟩

/-- Transport the pairing tests to the existing standalone API using the
same reduction data and polynomial suffix. -/
def projectedWitness (s : ReductionAdjoint.Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionAdjoint.Data s]) (base : Certificate (CVec a) (Tests s))
    (w : (extendOn s m view base).witness)
    (reduction : Certificate (ReductionAdjoint.Data s) (Tests s)) (source : reduction.witness)
    (same : source.val = viewedBase s m view w.val)
    (admissible : ∀ xs, reduction.premise.Mem source.val xs →
      base.premise.Mem (parentData s m w.val) xs) : (extend s m reduction).witness :=
  ⟨pairingData s m view w.val, fun xs hp => by
    have args := baseArgs_eval (a := width s) (b := blockWidth s m) (pairingData s m view w.val) xs
    have sameBase : AppendBlock.baseData (blockWidth s m) (pairingData s m view w.val) = source.val :=
      (pairingData_base s m view w.val).trans same.symm
    have pre : reduction.premise.Mem source.val xs := by
      have pre := (pull_mem _ _ _ _ _ _ args).mp hp
      rwa [sameBase] at pre
    have basePre : (extendOn s m view base).premise.Mem w.val xs :=
      (pull_mem _ _ _ _ _ _ (baseArgs_eval w.val xs)).mpr (admissible xs pre)
    have keep := (Region.inter_mem _ _ _ _).mp (w.property xs basePre)
    apply (Region.inter_mem _ _ _ _).mpr
    refine ⟨(pull_mem _ _ _ _ _ _ args).mpr ?_,
      (pull_mem _ _ _ _ _ _ (pairingArgs_eval s m view w.val xs)).mp keep.2⟩
    rw [show AppendBlock.baseData (blockWidth s m) (pairingData s m view w.val) = source.val from sameBase]
    exact source.property xs pre⟩

end
end AlpogeBuckmaster.Translation.ReductionActuatorPairing
