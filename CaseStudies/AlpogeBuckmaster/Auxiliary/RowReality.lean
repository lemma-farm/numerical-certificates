import Auxiliary.RowFamily

namespace AlpogeBuckmaster.Translation.RowFamily
open NumericalCertificates RealNode
noncomputable section

private theorem unpack_checks {Γ Δ : List TensorTy} (args : TensorMap Γ Δ)
    (fields : TensorMap Δ [R0,R0,R0,R0,Vec k,Vec k,Vec k]) (gram reality : TensorMap Δ [R0])
    (input : Tuple Tensor Γ) (o : Coord [])
    (h : allPositive [[],[],[],[],[k],[k],[k],[],[]]
      ((args.pipeMaps (fields.pairMaps (gram.pairMaps reality))).eval input)) :
    let env := args.eval input
    allPositive [[],[],[],[],[k],[k],[k]] (fields.eval env) ∧
      0 < (gram.eval env).get .here o ∧ 0 < (reality.eval env).get .here o := by
  rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,TensorMap.pairMaps_eval] at h
  let xs := fields.eval (args.eval input)
  let ys := gram.eval (args.eval input)
  let zs := reality.eval (args.eval input)
  have parts := (allPositive_append [[],[],[],[],[k],[k],[k]] [[],[]] xs (ys.append zs)).1 h
  have last := (allPositive_append [[]] [[]] ys zs).1 parts.2
  have entry (v : Tuple Tensor [R0]) (hv : allPositive [[]] v) : 0 < v.get .here o := by
    cases v with | cons _ _ => exact hv.1 o
  exact ⟨parts.1,entry ys last.1,entry zs last.2⟩

set_option maxHeartbeats 1600000 in
private theorem reality_eval (b : Block n) (env : Tuple Tensor (CellRows.Inputs b.tests b.degree))
    (out : Coord []) (hz : b.label = 0) :
    ((realityCheck b).eval env).get .here out = ∑ _ : Coord [], ∑ e : Coord [],
      (env.get (.next (.next (.next (.next (.next .here))))) e - ∑ u, ((env.get .here u).im)^2) := by
  rw [realityCheck,ite_eq_left hz]
  rfl

private theorem reality_run (s : Layout n) (b : Block n) (off : ℕ) (w : Tensor (Data s))
    (ε r z : Tensor R0) (v : Tensor (ComplexNode.CVec ((s.blocks.map Block.tests).sum))) (out : Coord [])
    (hz : b.label = 0) :
    let x := Tuple.cons ε (.cons r (.cons z (.cons v .nil)))
    let a := (CellRows.coefficientsAt b.tests b.degree (off+1) (.here : Slot [Data s] _)).eval (.cons w .nil)
    ((realityCheck b).eval ((blockArgs s b off).eval (.cons w x))).get .here out =
      ∑ _ : Coord [], ∑ e : Coord [], (ε e - ∑ u, (a u).im^2) := by
  intro x a
  rw [reality_eval _ _ _ hz]
  rfl

private theorem slack_mem (s : Layout n) (w : Tensor (Data s)) (ε : ℝ) (he : 0 < ε) :
    (certificate s).premise.Mem w (.cons (fun _ => ε) (.cons (fun _ => 0)
      (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))) := ⟨fun _ => he,trivial⟩

attribute [local irreducible] Region.Mem
attribute [local irreducible] allPositive TensorMap.eval TensorMap.pipeMaps TensorMap.pairMaps CellRows.fieldChecks CellRows.gramCheck
/-- Every component uses the same unpacked coefficient table, walls and test inputs. -/
theorem checked_outputs (s : Layout n) (b : Block n) (off : ℕ) (w : Tensor (Data s))
    (x : Tuple Tensor (Tests s)) (out : Coord []) (h : (blockChecks s b off).Mem w x) :
    let env := (blockArgs s b off).eval (.cons w x)
    allPositive [[],[],[],[],[b.tests],[b.tests],[b.tests]]
      ((CellRows.fieldChecks b.tests b.degree (b.label.1 * (s.azimuthOrder : ℤ))
        (s.mesh.cells b.cell).axis).eval env) ∧
    0 < ((CellRows.gramCheck b.tests b.degree).eval env).get .here out ∧
    0 < ((realityCheck b).eval env).get .here out := by
  simp only [blockChecks,Region.inter_mem] at h
  have pass := h.2
  unfold Region.Mem at pass
  exact unpack_checks (k := b.tests) (blockArgs s b off) _ _ _ (.cons w x) out pass

/-- The sum of squared imaginary parts is bounded by every positive slack.
Hence the decoder's real projection fixes every entry of a zero-label block. -/
theorem coefficients_real_at_zero (s : Layout n) (w : (certificate s).witness)
    (pre : List (Block n)) (b : Block n) (tail : List (Block n)) (hs : s.blocks = pre ++ b :: tail)
    (hz : b.label = 0) :
    let o := (4*n+1)+(pre.map Block.width).sum
    let a := (CellRows.coefficientsAt b.tests b.degree (o+1) (.here : Slot [Data s] _)).eval (.cons w.val .nil)
    ∀ u, ((a u).re : ℂ) = a u := by
  intro o a
  let err := ∑ u, (a u).im ^ 2
  have bounds (ε : ℝ) (he : 0 < ε) : 0 < -err + ε := by
    let x : Tuple Tensor (Tests s) := .cons (fun _ => ε) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))
    have hp : (certificate s).premise.Mem w.val x := slack_mem s w.val ε he
    have checked := checked_block s w pre b tail hs x hp
    have last := (checked_outputs s b o w.val x (fun i => Fin.elim0 i) checked).2.2
    rw [reality_run s b o w.val (fun _ => ε) (fun _ => 0) (fun _ => 0) (fun _ => 0) _ hz] at last
    change 0 < ∑ _ : Coord [], ∑ _ : Coord [], (ε - ∑ u, (a u).im^2) at last
    simpa [Coord,err,sub_eq_add_neg,add_comm] using last
  have h := (nonnegative_iff_positive_slack _).2 bounds
  intro u
  have le : (a u).im^2 ≤ err := Finset.single_le_sum (f := fun t => (a t).im^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ u)
  apply Complex.ext
  · rfl
  · change 0 = (a u).im
    nlinarith

end
end AlpogeBuckmaster.Translation.RowFamily
