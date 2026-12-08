import Translation.OffsetEnclosurePacked
import Auxiliary.AdjointEnclosurePack

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode ComplexNode
open InstantiationCandidate (Layout)
open private dataMap pull from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL
open private one baseArgs_eval pull_mem select_lift select_all from Translation.AppendBlock
noncomputable section

def extendedBase (s : Layout n) (m : ℕ) (w : Tensor (ExtendedData s m a)) : Tensor (CVec a) :=
  AppendBlock.baseData (blockWidth (count s) m) w

def viewedBase (s : Layout n) (m : ℕ) (view : TensorMap [CVec a] [ReductionCandidate.Data s])
    (w : Tensor (ExtendedData s m a)) : Tensor (ReductionCandidate.Data s) :=
  (view.eval (.cons (extendedBase s m w) .nil)).get .here

def extensionData (s : Layout n) (m : ℕ) (view : TensorMap [CVec a] [ReductionCandidate.Data s])
    (w : Tensor (ExtendedData s m a)) : Tensor (Data s m) :=
  AdjointEnclosure.packData (viewedBase s m view w) (AppendBlock.blockData a w)

theorem extensionData_base (s : Layout n) (m : ℕ) (view : TensorMap [CVec a] [ReductionCandidate.Data s])
    (w : Tensor (ExtendedData s m a)) :
    baseData s m (extensionData s m view w) = viewedBase s m view w :=
  AdjointEnclosure.pack_prefix _ _

theorem extensionData_block (s : Layout n) (m : ℕ) (view : TensorMap [CVec a] [ReductionCandidate.Data s])
    (w : Tensor (ExtendedData s m a)) :
    packedBlock s m (extensionData s m view w) = AppendBlock.blockData a w :=
  AdjointEnclosure.pack_suffix _ _

private theorem extensionInput_eval (s : Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionCandidate.Data s]) (w : Tensor (ExtendedData s m a)) :
    (extensionInput s m view).eval (.cons w .nil) = .cons (extensionData s m view w) .nil := by
  rw [extensionInput]
  erw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  have front : (AppendBlock.prefixMap a (blockWidth (count s) m)).eval (.cons w .nil) =
      .cons (extendedBase s m w) .nil := one _
  have reduction : view.eval (.cons (extendedBase s m w) .nil) = .cons (viewedBase s m view w) .nil := one _
  have suffix : (AppendBlock.suffixMap a (blockWidth (count s) m)).eval (.cons w .nil) =
      .cons (AppendBlock.blockData a w) .nil := one _
  rw [front, reduction, suffix]
  exact AdjointEnclosure.pack_eval _ _

private theorem extensionArgs_eval (s : Layout n) (m : ℕ)
    (view : TensorMap [CVec a] [ReductionCandidate.Data s]) (w : Tensor (ExtendedData s m a))
    (xs : Tuple Tensor (Tests s)) :
    (extensionArgs s m view).eval (.cons w xs) = .cons (extensionData s m view w) xs := by
  simp only [extensionArgs, dataMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((extensionInput s m view).eval (.cons w .nil)).append
    (selectTensors (.cons w xs) (liftRefs _ (inputRefs _))) = _
  rw [extensionInput_eval, select_lift, select_all]
  rfl

attribute [local irreducible] Region.Mem

theorem extensionChecks (s : Layout n) (m : ℕ) (base : Certificate (CVec a) (Tests s))
    (view : TensorMap [CVec a] [ReductionCandidate.Data s]) (w : (extend s m base view).witness)
    (xs : Tuple Tensor (Tests s)) (pre : base.premise.Mem (extendedBase s m w.val) xs) :
    (extraChecks s m).Mem (extensionData s m view w.val) xs := by
  have args := baseArgs_eval (a := a) (b := blockWidth (count s) m) w.val xs
  have pass := w.property xs ((pull_mem _ _ _ _ _ _ args).2 pre)
  simp only [extend, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ (extensionArgs_eval s m view w.val xs)).1 pass.2

def extendedBaseWitness (s : Layout n) (m : ℕ) (base : Certificate (CVec a) (Tests s))
    (view : TensorMap [CVec a] [ReductionCandidate.Data s]) (w : (extend s m base view).witness) :
    base.witness := by
  refine ⟨extendedBase s m w.val, fun xs pre => ?_⟩
  have args := baseArgs_eval (a := a) (b := blockWidth (count s) m) w.val xs
  have pass := w.property xs ((pull_mem _ _ _ _ _ _ args).2 pre)
  simp only [extend, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ args).1 pass.1

/-- An outer witness supplies the same packed offset checks. Its reduction view
also retains the unchanged reduction certificate and admissible tests. -/
def extendedWitness (s : Layout n) (m : ℕ) (base : Certificate (CVec a) (Tests s))
    (view : TensorMap [CVec a] [ReductionCandidate.Data s]) (w : (extend s m base view).witness)
    (reduction : (ReductionCandidate.certificate s).witness)
    (same : reduction.val = viewedBase s m view w.val)
    (admit : ∀ xs, (ReductionCandidate.certificate s).premise.Mem reduction.val xs →
      base.premise.Mem (extendedBase s m w.val) xs) :
    (candidate s m).witness := by
  let data := extensionData s m view w.val
  have shared : baseData s m data = reduction.val := (extensionData_base s m view w.val).trans same.symm
  refine ⟨data, fun xs prem => ?_⟩
  have args := baseArgs_eval (a := baseWidth s) (b := blockWidth (count s) m) data xs
  have h : (ReductionCandidate.certificate s).premise.Mem (baseData s m data) xs :=
    (pull_mem _ _ _ _ _ _ args).1 prem
  have pre : (ReductionCandidate.certificate s).premise.Mem reduction.val xs := shared ▸ h
  have pass : (ReductionCandidate.certificate s).conclusion.Mem (baseData s m data) xs :=
    shared.symm ▸ reduction.property xs pre
  have suffix := extensionChecks s m base view w xs (admit xs pre)
  simp only [candidate, Region.inter_mem]
  exact ⟨(pull_mem _ _ _ _ _ _ args).2 pass, suffix⟩

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
