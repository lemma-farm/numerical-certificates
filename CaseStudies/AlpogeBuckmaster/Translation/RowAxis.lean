import Translation.RowTraces
import Translation.RowPositivity

namespace AlpogeBuckmaster.Translation.CellRows
open NumericalCertificates CellPolynomials RealNode ComplexNode Breakdown.CertCell Breakdown.CellCert.CellAnalysis
noncomputable section

private abbrev Fields (t : ℕ) := [R0,R0,R0,R0,Vec t,Vec t,Vec t]
private def traceSlot (c : Fin 2) : Slot (Fields tests) (Vec tests) :=
  if c = 0 then .next (.next (.next (.next (.next .here)))) else .next (.next (.next (.next (.next (.next .here)))))

def fieldInput (a : Tensor (Coeff tests d)) (K : CellBox) (ε r z : ℝ) (vector : Tensor (CVec tests)) :
    Tuple Tensor (Inputs tests d) :=
  .cons a (.cons (fun _ => K.r₁) (.cons (fun _ => K.r₂) (.cons (fun _ => K.z₁)
    (.cons (fun _ => K.z₂) (.cons (fun _ => ε) (.cons (fun _ => r) (.cons (fun _ => z) (.cons vector .nil))))))))

private def height (K : CellBox) (z : ℝ) : Tensor R0 := fun _ =>
  ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ((2*z-K.z₁-K.z₂)/(K.z₂-K.z₁))

private def traces (a : Tensor (Coeff tests d)) (K : CellBox) (z : ℝ) :=
  (axisTraces (.here : Slot [Coeff tests d,R0] _) (.next .here)).eval (.cons a (.cons (height K z) .nil))

private def margin (t : Tensor (CMat tests 2)) (ε : ℝ) (c : Fin 2) :=
  (axisMargin (.here : Slot [CMat tests 2,R0] _) (.next .here) true c).eval (.cons t (.cons (fun _ => ε) .nil))

set_option maxHeartbeats 1600000 in
private theorem trace_output (a : Tensor (Coeff tests d)) (K : CellBox) (ε r z : ℝ)
    (v : Tensor (CVec tests)) (m : ℤ) (c : Fin 2) :
    ((fieldChecks tests d m true).eval (fieldInput a K ε r z v)).get (traceSlot c) =
      margin (traces a K z) ε c := by
  fin_cases c <;> rfl

attribute [local irreducible] TensorMap.eval fieldChecks
/-- The paper's two trace conditions follow from the actual residuals at all positive slacks. -/
theorem axis_vanishes (a : Tensor (Coeff tests d)) (K : CellBox) (valid : IsCellBox K)
    (axis : K.IsAxis) (z : ℝ) (v : Tensor (CVec tests)) (m : ℤ)
    (check : ∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[tests],[tests],[tests]]
      ((fieldChecks tests d m true).eval (fieldInput a K ε 0 z v))) (i : Fin tests) (c : Fin 2) :
    (tablePoly a i (c.castLE (by decide : 2 ≤ 3))).eval K (0,z) = 0 := by
  let value := (tablePoly a i (c.castLE (by decide : 2 ≤ 3))).eval K (0,z)
  have pass (ε : ℝ) (he : 0 < ε) : 0 < -‖value‖ + ε := by
    have selectSlot (xs : Tuple Tensor (Fields tests))
        (h : allPositive [[],[],[],[],[tests],[tests],[tests]] xs) :
        0 < xs.get (traceSlot c) (vecCoord i) := by
      match xs with
      | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))))) =>
        fin_cases c
        · exact h.2.2.2.2.2.1 _
        · exact h.2.2.2.2.2.2.1 _
    have h := selectSlot ((fieldChecks tests d m true).eval (fieldInput a K ε 0 z v)) (check ε he)
    rw [trace_output] at h
    have out := axisMargin_eval (.here : Slot [CMat tests 2,R0] _) (.next .here)
      (.cons (traces a K z) (.cons (fun _ => ε) .nil)) c i ε (fun _ => rfl)
    have trace := axisTraces_paper (.here : Slot [Coeff tests d,R0] _) (.next .here)
      (.cons a (.cons (height K z) .nil)) K valid axis z (by intro o; change height K z o = K.refZ z; simp [height,Coord,CellBox.refZ]) i c
    change traces a K z (pairCoord i c) = value at trace
    change margin (traces a K z) ε c (vecCoord i) = ε - ‖traces a K z (pairCoord i c)‖ at out
    rwa [out,trace,sub_eq_add_neg,add_comm] at h
  have h := (nonnegative_iff_positive_slack _).2 pass
  exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))

end
end AlpogeBuckmaster.Translation.CellRows

namespace AlpogeBuckmaster.Translation.RowFamily
open NumericalCertificates CellPolynomials ComplexNode Breakdown.CertCell Breakdown.CellCert.CellAnalysis
noncomputable section

private def zeroVector (s : Layout n) : Tensor (CVec ((s.blocks.map Block.tests).sum)) := fun _ => 0
def fieldTestVector (s : Layout n) (b : BlockId s) :=
  (takePrefix (k := (block s b).tests) (.here : Slot [CVec ((s.blocks.map Block.tests).sum)] _)).eval
    (.cons (zeroVector s) .nil)

private theorem fieldPremise (s : Layout n) (w : Tensor (Data s)) (ε r z : ℝ) (he : 0 < ε) :
    (certificate s).premise.Mem w (.cons (fun _ => ε) (.cons (fun _ => r)
      (.cons (fun _ => z) (.cons (zeroVector s) .nil)))) := ⟨fun _ => he,trivial⟩

attribute [local irreducible] TensorMap.eval Region.Mem allPositive
/-- The field residuals hold at every physical point, using the same block
coefficients and physical walls as the decoded mesh. -/
theorem block_fields (s : Layout n) (w : (certificate s).witness) (b : BlockId s) (ε r z : ℝ) (he : 0 < ε) :
    let B := block s b
    let K := CellMesh.decodeBox (meshData s w.val) B.cell
    allPositive [[],[],[],[],[B.tests],[B.tests],[B.tests]]
      ((CellRows.fieldChecks B.tests B.degree (B.label.1 * (s.azimuthOrder : ℤ)) (s.mesh.cells B.cell).axis).eval
        (CellRows.fieldInput (blockCoefficients s w.val b) K ε r z (fieldTestVector s b))) := by
  intro B K
  let x : Tuple Tensor (Tests s) := .cons (fun _ => ε) (.cons (fun _ => r) (.cons (fun _ => z) (.cons (zeroVector s) .nil)))
  have hp : (certificate s).premise.Mem w.val x := fieldPremise s w.val ε r z he
  have split : s.blocks = s.blocks.take b.val ++ B :: s.blocks.drop (b.val+1) := by
    change s.blocks = s.blocks.take b.val ++ s.blocks[b.val] :: _
    rw [List.getElem_cons_drop, List.take_append_drop]
  have checked := checked_block s w _ _ _ split x hp
  have pass := (checked_outputs s B (blockOffset s b) w.val x (fun i => Fin.elim0 i) checked).1
  have e := blockArgs_eval s w.val b (fun _ => ε) (fun _ => r) (fun _ => z) (zeroVector s)
  dsimp only [x] at pass
  rw [e] at pass
  exact pass

private theorem axis_flag (s : Layout n) (w : (certificate s).witness) (i : Fin n)
    (ax : (CellMesh.decodeBox (meshData s w.val) i).IsAxis) : (s.mesh.cells i).axis = true := by
  have h := (CellMesh.cell_of_witness s.mesh (meshWitness s w) i).2.1
  cases flag : (s.mesh.cells i).axis
  · rw [flag] at h
    change 0 < CellMesh.readWall (meshData s w.val) (CellMesh.wall i 0) at h
    exact (h.ne' ax).elim
  · rfl

/-- The two `test_axis` components of the original row at any physical height. -/
theorem tested_axis (s : Layout n) (w : (certificate s).witness) (a : Fin (Fintype.card (RowIndex s))) (p : ℝ × ℝ) :
    let R := decodeRows s w.val
    let box := CellMesh.decodeBox (meshData s w.val)
    (box (R.cellOf a)).IsAxis → p.1 = 0 → R.testValue box a 0 p = 0 ∧ R.testValue box a 1 p = 0 := by
  intro R box ax hp
  obtain ⟨b,t,hc,hl,ht⟩ := row_representation s w.val a
  let B := block s b
  let K := box B.cell
  have axK : K.IsAxis := by
    change (box ((decodeRows s w.val).cellOf a)).IsAxis at ax
    rw [hc] at ax
    exact ax
  have hflag := axis_flag s w B.cell axK
  have vanishes (c : Fin 2) := CellRows.axis_vanishes (blockCoefficients s w.val b) K
    ((mesh_valid s w).box_valid B.cell) axK p.2 (fieldTestVector s b) (B.label.1*(s.azimuthOrder : ℤ))
    (fun ε he => by
      have checks := block_fields s w b ε 0 p.2 he
      dsimp only at checks
      rw [hflag] at checks
      exact checks) t c
  have ep : p = (0,p.2) := Prod.ext hp rfl
  unfold RowValues.testValue
  change (decodeRows s w.val).cellOf a = _ at hc
  dsimp only [R]
  rw [hc,hl,ht,representative_field s w b t,representative_field s w b t]
  rw [ep]
  exact ⟨vanishes 0,vanishes 1⟩

end
end AlpogeBuckmaster.Translation.RowFamily
