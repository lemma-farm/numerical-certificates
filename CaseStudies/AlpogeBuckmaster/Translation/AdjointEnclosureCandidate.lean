import Certificate.AdjointEnclosureCandidate
import Auxiliary.AdjointEnclosurePack
import Translation.AdjointEnclosure

namespace AlpogeBuckmaster.Translation.AdjointEnclosureCandidate
open NumericalCertificates RealNode ComplexNode
open AdjointEnclosure (Layout Tests)
open private dataMap pull from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL
open private one baseArgs_eval pull_mem select_lift select_all from Translation.AppendBlock
noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s a)) : Tensor (CVec a) :=
  AppendBlock.baseData (AdjointEnclosure.blockWidth s) w

def viewedBase (s : Layout n) (view : TensorMap [CVec a] [AdjointCandidate.Data s.base])
    (w : Tensor (Data s a)) : Tensor (AdjointCandidate.Data s.base) :=
  (view.eval (.cons (baseData s w) .nil)).get .here

def enclosureData (s : Layout n) (view : TensorMap [CVec a] [AdjointCandidate.Data s.base])
    (w : Tensor (Data s a)) : Tensor (AdjointEnclosure.Data s) :=
  AdjointEnclosure.packData (viewedBase s view w) (AppendBlock.blockData a w)

theorem enclosure_base (s : Layout n) (view : TensorMap [CVec a] [AdjointCandidate.Data s.base])
    (w : Tensor (Data s a)) : AdjointEnclosure.baseData s (enclosureData s view w) = viewedBase s view w :=
  AdjointEnclosure.pack_prefix _ _

private theorem enclosureInput_eval (s : Layout n) (view : TensorMap [CVec a] [AdjointCandidate.Data s.base])
    (w : Tensor (Data s a)) :
    (enclosureInput s view).eval (.cons w .nil) = .cons (enclosureData s view w) .nil := by
  rw [enclosureInput]
  erw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  have base : (AppendBlock.prefixMap a (AdjointEnclosure.blockWidth s)).eval (.cons w .nil) =
      .cons (baseData s w) .nil := one _
  have field : view.eval (.cons (baseData s w) .nil) = .cons (viewedBase s view w) .nil := one _
  have suffix : (AppendBlock.suffixMap a (AdjointEnclosure.blockWidth s)).eval (.cons w .nil) =
      .cons (AppendBlock.blockData a w) .nil := one _
  rw [base, field, suffix]
  exact AdjointEnclosure.pack_eval _ _

private theorem enclosureArgs_eval (s : Layout n) (view : TensorMap [CVec a] [AdjointCandidate.Data s.base])
    (w : Tensor (Data s a)) (xs : Tuple Tensor (Tests s)) :
    (enclosureArgs s view).eval (.cons w xs) = .cons (enclosureData s view w) xs := by
  simp only [enclosureArgs, dataMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((enclosureInput s view).eval (.cons w .nil)).append
    (selectTensors (.cons w xs) (liftRefs _ (inputRefs _))) = _
  rw [enclosureInput_eval,select_lift,select_all]
  rfl

attribute [local irreducible] Region.Mem

def baseWitness (s : Layout n) (base : Certificate (CVec a) (Tests s))
    (view : TensorMap [CVec a] [AdjointCandidate.Data s.base]) (w : (extend s base view).witness) :
    base.witness := by
  refine ⟨baseData s w.val, fun xs hp => ?_⟩
  have args := baseArgs_eval (a := a) (b := AdjointEnclosure.blockWidth s) w.val xs
  have pass := w.property xs ((pull_mem _ _ _ _ _ _ args).mpr hp)
  simp only [extend,Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ args).mp pass.1

set_option maxHeartbeats 1000000 in
/-- Combine the suffix residuals with the adjoint checks already supplied by
the prefix witness, identified by the same view used in the finite program. -/
def enclosureWitness (s : Layout n) (base : Certificate (CVec a) (Tests s))
    (view : TensorMap [CVec a] [AdjointCandidate.Data s.base]) (w : (extend s base view).witness)
    (field : (AdjointCandidate.certificate s.base).witness) (same : field.val = viewedBase s view w.val)
    (admissible : ∀ xs : Tuple Tensor (Tests s), (∀ o : Coord [], 0 < xs.get .here o) →
      base.premise.Mem (baseData s w.val) xs) : (AdjointEnclosure.certificate s).witness := by
  let d := enclosureData s view w.val
  refine ⟨d, fun xs hp => ?_⟩
  let args := baseArgs_eval (a := a) (b := AdjointEnclosure.blockWidth s) w.val xs
  have positive : ∀ o : Coord [], 0 < xs.get .here o := by
    cases xs with | cons ε xs =>
    unfold Region.Mem at hp
    exact hp.1
  have pass := w.property xs ((pull_mem _ _ _ _ _ _ args).mpr (admissible xs positive))
  simp only [extend,Region.inter_mem] at pass
  have fieldPremise : (AdjointCandidate.certificate s.base).premise.Mem field.val xs := by
    cases xs with | cons ε xs =>
    unfold Region.Mem at hp ⊢
    exact hp
  have baseEq : AdjointEnclosure.baseData s d = field.val := (enclosure_base s view w.val).trans same.symm
  have fieldPass : (AdjointCandidate.certificate s.base).conclusion.Mem (AdjointEnclosure.baseData s d) xs :=
    baseEq.symm ▸ field.property xs fieldPremise
  simp only [AdjointEnclosure.certificate,Region.inter_mem]
  refine ⟨(pull_mem _ _ _ _ _ _ (baseArgs_eval (a := AdjointEnclosure.headWidth s)
    (b := AdjointEnclosure.blockWidth s) d xs)).mpr fieldPass, ?_⟩
  exact (pull_mem _ _ _ _ _ _ (enclosureArgs_eval s view w.val xs)).mp pass.2

end
end AlpogeBuckmaster.Translation.AdjointEnclosureCandidate
