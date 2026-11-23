import Certificate.AppendBlock
import Auxiliary.RowFamily
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.AppendBlock
open NumericalCertificates RealNode ComplexNode
open private liftRefs inputRefs from NumericalCertificates.DSL
open private dataMap pull from Certificate.AppendBlock
noncomputable section

def baseData (b : ℕ) (w : Tensor (Data a b)) : Tensor (CVec a) :=
  ((prefixMap a b).eval (.cons w .nil)).get .here

def blockData (a : ℕ) (w : Tensor (Data a b)) : Tensor (Vec b) :=
  ((suffixMap a b).eval (.cons w .nil)).get .here

theorem baseData_entry (w : Tensor (Data a b)) (i : Fin a) :
    baseData b w (vecCoord i) = w (vecCoord (i.castLE (Nat.le_add_right _ _))) :=
  RowFamily.takePrefix_eval (.here : Slot [Data a b] _) (.cons w .nil) (Nat.le_add_right a b) i

theorem blockData_entry (w : Tensor (Data a b)) (i : Fin b) :
    blockData a w (vecCoord i) = (w (vecCoord ⟨a+i.val,Nat.add_lt_add_left i.isLt a⟩)).re := by
  let addr : Fin (a+b) := ⟨a+i.val,Nat.add_lt_add_left i.isLt a⟩
  change (∑ j : Coord [a+b],
    (((if (j 0).val-((a : ℤ)+i.val)=0 then 1 else 0 : ℤ) : ℝ) * (w j).re)) = _
  rw [← Nat.cast_add]
  exact CellRows.endpoint_eval (.here : Slot [Data a b] _) (.cons w .nil) addr (fun u => Fin.elim0 u)

private theorem select_lift (p : Tensor P) (xs : Tuple Tensor ts) (refs : Tuple (Slot ts) us) :
    selectTensors (.cons p xs) (liftRefs P refs) = selectTensors xs refs := by
  induction refs with
  | nil => rfl
  | cons i refs ih => exact congrArg (Tuple.cons (xs.get i)) ih

private theorem select_all (xs : Tuple Tensor ts) : selectTensors xs (inputRefs ts) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Tuple.cons x (selectTensors (.cons x xs) (liftRefs _ (inputRefs _))) = _
    rw [select_lift,ih]

private theorem one (xs : Tuple Tensor [t]) : xs = .cons (xs.get .here) .nil := by
  cases xs with | cons v tail => cases tail; rfl

private theorem baseArgs_eval (w : Tensor (Data a b)) (xs : Tuple Tensor ts) :
    (baseArgs a b ts).eval (.cons w xs) = .cons (baseData b w) xs := by
  simp only [baseArgs,dataMap,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  change ((prefixMap a b).eval (.cons w .nil)).append (selectTensors (.cons w xs) (liftRefs _ (inputRefs _))) = _
  rw [select_lift,select_all,one ((prefixMap a b).eval _)]
  rfl

private theorem blockArgs_eval (w : Tensor (Data a b)) (ε : Tensor R0) (xs : Tuple Tensor ts) :
    (blockArgs a b ts).eval (.cons w (.cons ε xs)) = .cons (blockData a w) (.cons ε .nil) := by
  simp only [blockArgs,dataMap,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  change ((suffixMap a b).eval (.cons w .nil)).append (.cons ε .nil) = _
  rw [one ((suffixMap a b).eval _)]
  rfl

private theorem pull_mem (args : TensorMap (P :: T) (Q :: S)) (r : Region Q S) (p : Tensor P)
    (xs : Tuple Tensor T) (q : Tensor Q) (ys : Tuple Tensor S)
    (h : args.eval (.cons p xs) = .cons q ys) :
    (pull args r).Mem p xs ↔ r.Mem q ys := by
  simp only [pull,Region.Mem,TensorMap.pipeMaps_eval,h]

variable (base : Certificate (CVec a) (R0 :: ts)) (block : Certificate (Vec b) [R0])

/-- Recover the original component and all its original test quantifiers. -/
def baseWitness (w : (certificate base block).witness) : base.witness :=
  ⟨baseData b w.val, fun xs hp => by
    have pass := w.property xs ((pull_mem _ _ _ _ _ _ (baseArgs_eval _ _)).mpr hp)
    exact (pull_mem _ _ _ _ _ _ (baseArgs_eval _ _)).mp ((Region.inter_mem _ _ _ _).mp pass).1⟩

/-- Each admitted block test must extend to an admitted test of the base.
For positive-slack certificates the remaining input tensors can all be zero. -/
def blockWitness (w : (certificate base block).witness)
    (extend : ∀ ε, block.premise.Mem (blockData a w.val) (.cons ε .nil) →
      ∃ xs : Tuple Tensor ts, base.premise.Mem (baseData b w.val) (.cons ε xs)) : block.witness :=
  ⟨blockData a w.val, fun tests hp => by
    cases tests with | cons ε tail =>
      cases tail
      obtain ⟨xs,hxs⟩ := extend ε hp
      have pass := w.property _ ((pull_mem _ _ _ _ _ _ (baseArgs_eval _ _)).mpr hxs)
      exact (pull_mem _ _ _ _ _ _ (blockArgs_eval _ _ _)).mp ((Region.inter_mem _ _ _ _).mp pass).2⟩

end
end AlpogeBuckmaster.Translation.AppendBlock
