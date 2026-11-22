import Certificate.RowFamily
import Auxiliary.CellMesh

namespace AlpogeBuckmaster.Translation.RowFamily
open NumericalCertificates
noncomputable section

def meshData (s : Layout n) (w : Tensor (Data s)) : Tensor (CellMesh.Data n) :=
  (takePrefix (.here : Slot [Data s] _)).eval (.cons w .nil)

private def atSlack (s : Layout n) (ε : Tensor R0) : Tuple Tensor (Tests s) :=
  .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))

private theorem meshSelect_eval (s : Layout n) (w : Tensor (Data s)) (ε : Tensor R0) :
    (meshSelect s).eval (.cons w (atSlack s ε)) = .cons (meshData s w) (.cons ε .nil) := rfl

attribute [local irreducible] Region.Mem

/-- Restricting a family witness to its mesh prefix proves the mesh certificate.
The same arbitrary slack tensor is used for the premise and conclusion. -/
def meshWitness (s : Layout n) (w : (certificate s).witness) : (CellMesh.certificate s.mesh).witness := by
  refine ⟨meshData s w.val, ?_⟩
  intro xs hp
  cases xs with | cons ε tail =>
    cases tail
    have familyPremise : (certificate s).premise.Mem w.val (atSlack s ε) := by
      unfold Region.Mem at hp ⊢
      exact hp
    have pass := w.property (atSlack s ε) familyPremise
    simp only [certificate, Region.inter_mem] at pass
    have h : (meshChecks s).Mem w.val (atSlack s ε) := pass.1
    unfold Region.Mem at h ⊢
    change allPositive _ ((TensorMap.pipeMaps (meshSelect s) (CellMesh.certificate s.mesh).conclusion.residuals).eval
      (.cons w.val (atSlack s ε))) at h
    rwa [TensorMap.pipeMaps_eval, meshSelect_eval] at h

/-- Membership, completeness and uniqueness of the tested sign orbits follow
from the finite layout check, even when the list of blocks is empty. -/
theorem layout_valid (s : Layout n) (w : (certificate s).witness) : s.valid := by
  let x := atSlack s (fun _ => 1)
  have hp : (certificate s).premise.Mem w.val x := by
    unfold Region.Mem
    exact ⟨fun _ => zero_lt_one,trivial⟩
  have h := w.property x hp
  simp only [certificate, Region.inter_mem] at h
  have hl : (layoutCheck s).Mem w.val x := h.2.1
  unfold Region.Mem at hl
  by_contra hn
  have row := hl.1 (fun i => Fin.elim0 i)
  change 0 < ((if s.valid then 1 else 0 : ℤ) : ℝ) at row
  simp [hn] at row

private theorem from_prefix (s : Layout n) (pre : List (Block n)) (b : Block n) (tail : List (Block n))
    (o : ℕ) (w : Tensor (Data s)) (x : Tuple Tensor (Tests s))
    (h : (blocksFrom s o (pre ++ b :: tail)).Mem w x) :
    (blockChecks s b (o+(pre.map Block.width).sum)).Mem w x := by
  induction pre generalizing o with
  | nil => simpa only [List.map_nil,List.sum_nil,Nat.add_zero] using ((Region.inter_mem _ _ _ _).1 h).1
  | cons a pre ih =>
    have ht := ((Region.inter_mem _ _ _ _).1 h).2
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using ih (o+a.width) ht

/-- Each row block uses exactly the coefficient and weight segment following
the preceding blocks. This also covers zero-test blocks. -/
theorem checked_block (s : Layout n) (w : (certificate s).witness)
    (pre : List (Block n)) (b : Block n) (tail : List (Block n)) (hs : s.blocks = pre ++ b :: tail)
    (x : Tuple Tensor (Tests s)) (hx : (certificate s).premise.Mem w.val x) :
    (blockChecks s b ((4*n+1)+(pre.map Block.width).sum)).Mem w.val x := by
  have h := w.property x hx
  simp only [certificate, Region.inter_mem] at h
  apply from_prefix s pre b tail
  rw [← hs]
  exact h.2.2

end
end AlpogeBuckmaster.Translation.RowFamily
