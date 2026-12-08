import Certificate.CellReductionModel
import Translation.CellReductionJoin
import Translation.CellLeafQuery
import Translation.InstanceDataModelEvalPoint
import Translation.JetSelectedIndex
import Auxiliary.ShiftPoints

namespace AlpogeBuckmaster.Translation.CellReduction.Model
open NumericalCertificates RealNode DefectFields Breakdown Breakdown.CertCell
open CellCalculus (ownSolid)
open Breakdown.CellCert.CellAnalysis
open ShiftEnclosure (vectorTensor)
open private one from Translation.AppendBlock
open private dataMap from Certificate.AppendBlock
open private inBox radiusFlag outside multiplyFlag avoidFlag from Certificate.CellReductionModel
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private member_of_fold from Auxiliary.CellMesh
open TensorMap (pipeMaps_eval pairMaps_eval)
open Classical
noncomputable section

def modelTests (ε σ : ℝ) (y : Space) (h : ℝ) (u : Space) : Tuple Tensor Tests :=
  .cons (fun _ => ε) (.cons (fun _ => σ) (.cons (vectorTensor y)
    (.cons (fun _ => h) (.cons (vectorTensor u) .nil))))

abbrev box (s : Layout P n) (w : Tensor P) : Fin n → CellBox := CellMesh.decodeBox (CellReduction.read s.walls w)

def modelEnv (w : Tensor P) (ε σ : ℝ) (y : Space) (h : ℝ) (u : Space) : Tuple Tensor (Args P) :=
  .cons w (modelTests ε σ y h u)

private def scalarPoint : Coord [] := fun i => i.elim0

private theorem sum_unit (f : Coord [] → ℝ) : (∑ o, f o) = f scalarPoint := by
  apply Finset.sum_eq_single scalarPoint _ (by simp)
  intro o _ hn
  exact (hn (funext fun i => i.elim0)).elim

private theorem scalarTuple (xs : Tuple Tensor [R0]) : xs = .cons (fun _ => xs.get .here scalarPoint) .nil := by
  cases xs with | cons value tail =>
  cases tail
  congr 1
  funext i
  exact congrArg value (funext fun j => j.elim0)

theorem modelArgs_eval (s : Layout P n) (w : Tensor P) (ε σ : ℝ) (y : Space) (h : ℝ) (u : Space) :
    (modelArgs s).eval (modelEnv w ε σ y h u) = .cons (CellReduction.read s.data w)
      (.cons (CellReduction.read s.walls w) (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))) := by
  simp only [modelArgs, dataMap, pipeMaps_eval, pairMaps_eval]
  change (s.data.eval (.cons w .nil)).append ((s.walls.eval (.cons w .nil)).append
    (Tuple.cons (F := Tensor) (a := R0) (fun _ => σ) (.cons (vectorTensor y) .nil))) = _
  rw [one (s.data.eval _), one (s.walls.eval _)]
  rfl

private theorem boxIndicator (s : InstanceModel.Layout n) (w : Tensor (InstanceModel.Data s))
    (B : CellBox) (r z a : ℝ) (θ : ℂ) (σ : ℝ) :
    (inBox s).eval (.cons w (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂)
      (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) (.cons (fun _ => r)
      (.cons (fun _ => z) (.cons (fun _ => a) (.cons (fun _ => θ) (.cons (fun _ => σ) .nil)))))))))) =
      .cons (fun _ => if (r,z) ∈ B.rect then 1 else 0) .nil := by
  unfold inBox
  dsimp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot]
  simp only [TensorMap.eval, Step.eval, selectTensors, sumPositions, lookup, Tuple.get,
    JetSpline.nonnegativeSide_eval, Expr.eval]
  simp only [sum_unit, CellBox.rect, Set.mem_prod, Set.mem_Icc, sub_nonneg]
  split_ifs <;> simp_all

theorem boxFlag_eval (s : Layout P n) (K : Fin n) (w : Tensor P) (ε σ : ℝ)
    (y : Space) (h : ℝ) (u : Space) :
    (boxFlag s K).eval (modelEnv w ε σ y h u) = .cons (fun _ => if y ∈ (box s w K).solid then 1 else 0) .nil := by
  have prep := InstanceModel.prepareEval_eval s.model K (CellReduction.read s.data w)
    (CellReduction.read s.walls w) σ y
  change (InstanceModel.prepareEval s.model K).eval (.cons (CellReduction.read s.data w)
    (.cons (CellReduction.read s.walls w) (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))) = _ at prep
  rw [boxFlag, pipeMaps_eval, pipeMaps_eval, modelArgs_eval, prep, boxIndicator]
  have rect : ((pointPlane y).1, |y 2|) ∈ (box s w K).rect ↔ y ∈ (box s w K).solid := by
    simp only [CellBox.rect, CellBox.solid, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq, pointPlane,
      Breakdown.CellCert.CellAnalysis.cylRadius, cylHeight, and_assoc]
  by_cases h : y ∈ (box s w K).solid
  · rw [ite_eq_left (rect.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hr => h (rect.mp hr)), ite_eq_right h]

private theorem radiusIndicator (s : InstanceModel.Layout n) (w : Tensor (InstanceModel.Data s))
    (B : CellBox) (r z a : ℝ) (θ : ℂ) (σ : ℝ) :
    (radiusFlag s).eval (.cons w (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂)
      (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) (.cons (fun _ => r)
      (.cons (fun _ => z) (.cons (fun _ => a) (.cons (fun _ => θ) (.cons (fun _ => σ) .nil)))))))))) =
      .cons (fun _ => if 0 < r then 1 else 0) .nil := by
  unfold radiusFlag
  dsimp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot]
  simp only [TensorMap.eval, Step.eval, selectTensors, sumPositions, lookup, Tuple.get,
    JetSpline.nonnegativeSide_eval, Expr.eval, sum_unit, neg_nonneg]
  by_cases hr : 0 < r
  · simp [hr, hr.not_ge]
  · simp [hr, le_of_not_gt hr]

theorem positiveRadius_eval (s : Layout P n) (K : Fin n) (w : Tensor P) (ε σ : ℝ)
    (y : Space) (h : ℝ) (u : Space) :
    (positiveRadius s K).eval (modelEnv w ε σ y h u) =
      .cons (fun _ => if 0 < Breakdown.CellCert.CellAnalysis.cylRadius y then 1 else 0) .nil := by
  have prep := InstanceModel.prepareEval_eval s.model K (CellReduction.read s.data w)
    (CellReduction.read s.walls w) σ y
  change (InstanceModel.prepareEval s.model K).eval (.cons (CellReduction.read s.data w)
    (.cons (CellReduction.read s.walls w) (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))) = _ at prep
  rw [positiveRadius, pipeMaps_eval, pipeMaps_eval, modelArgs_eval, prep, radiusIndicator]
  rfl

private theorem multiply_one : multiplyFlag.eval (.cons (fun _ => 1) (.cons (fun _ => 1) .nil)) =
    .cons (fun _ => 1) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], (1*1 : ℝ)) .nil = _
  simp only [sum_unit, one_mul]

private theorem avoid_one : avoidFlag.eval (.cons (fun _ => 0) (.cons (fun _ => 1) .nil)) =
    .cons (fun _ => 1) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ((1-0)*1 : ℝ)) .nil = _
  simp only [sum_unit, sub_zero, one_mul]

private theorem outside_eval (s : Layout P n) (w : Tensor P) (ε σ : ℝ) (y : Space) (h : ℝ) (u : Space)
    (ks : List (Fin n)) (hout : ∀ K ∈ ks, y ∉ (box s w K).solid) :
    (outside s ks).eval (modelEnv w ε σ y h u) = .cons (fun _ => 1) .nil := by
  induction ks with
  | nil => rfl
  | cons K tails ih =>
    have first := hout K List.mem_cons_self
    have rest := ih (fun L hL => hout L (List.mem_cons_of_mem _ hL))
    rw [outside, pipeMaps_eval, pairMaps_eval, boxFlag_eval, ite_eq_right first, rest]
    exact avoid_one

attribute [local irreducible] modelArgs boxFlag positiveRadius outside inBox radiusFlag marginsArgs

set_option maxHeartbeats 750000 in
theorem ownFlag_eval (s : Layout P n) (K : Fin n) (w : Tensor P) (ε σ : ℝ)
    (y : Space) (h : ℝ) (u : Space) (hy : y ∈ ownSolid (box s w) K) :
    (ownFlag s K).eval (modelEnv w ε σ y h u) = .cons (fun _ => 1) .nil := by
  have hout (L : Fin n) (hL : L ∈ (List.finRange n).filter (· ≠ K)) : y ∉ (box s w L).solid :=
    hy.2.2 L (of_decide_eq_true (List.mem_filter.mp hL).2)
  simp only [ownFlag, pipeMaps_eval, pairMaps_eval, boxFlag_eval, positiveRadius_eval,
    ite_eq_left hy.1, ite_eq_left hy.2.1, outside_eval s w ε σ y h u _ hout]
  change multiplyFlag.eval ((multiplyFlag.eval (.cons (fun _ => 1) (.cons (fun _ => 1) .nil))).append
    (.cons (fun _ => 1) .nil)) = _
  rw [multiply_one]
  exact multiply_one

theorem owned_margin (s : Layout P n) (w : Tensor P) (K : Fin n) (ε σ : ℝ) (y : Space) (h : ℝ) (u : Space)
    (hy : y ∈ ownSolid (box s w) K) (raw : TensorMap Values [R0])
    (pass : (testMargin s K raw).Mem w (modelTests ε σ y h u)) :
    allPositive [[]] (raw.eval ((marginsArgs s K).eval (modelEnv w ε σ y h u))) := by
  simp only [testMargin, Region.Mem, pipeMaps_eval, pairMaps_eval] at pass
  let t := raw.eval ((marginsArgs s K).eval (modelEnv w ε σ y h u))
  change allPositive [[]] (CellLeafQuery.maskMargin.eval
    ((((ownFlag s K).eval (modelEnv w ε σ y h u)).append t).append (.cons (fun _ => ε) .nil))) at pass
  rw [ownFlag_eval s K w ε σ y h u hy, scalarTuple t] at pass
  change allPositive [[]] (CellLeafQuery.maskMargin.eval
    (.cons (fun _ => 1) (.cons (fun _ => t.get .here scalarPoint) (.cons (fun _ => ε) .nil)))) at pass
  rw [CellLeafQuery.maskMargin_eval, ite_eq_right (one_ne_zero : (1:ℝ) ≠ 0)] at pass
  rwa [← scalarTuple t] at pass

private theorem premise_mem (w : Tensor P) (ε σ : ℝ) (y : Space) (h : ℝ) (u : Space)
    (he : 0 < ε) (hh : h ∈ Set.Ioo (0:ℝ) 1) :
    (premise (P := P)).Mem w (modelTests ε σ y h u) := by
  change (∀ _ : Coord [], 0 < ε) ∧ (∀ _ : Coord [], 0 < h) ∧
    (∀ _ : Coord [], 0 < ∑ _ : Coord [], (1-h)) ∧ True
  simp only [sum_unit]
  exact ⟨fun _ => he, fun _ => hh.1, fun _ => sub_pos.mpr hh.2, trivial⟩

/-- An admitted Cartesian test retains every original margin on its own solid. -/
theorem tests_pass (s : Layout P n) (w : (certificate s).witness) (K : Fin n) (ε σ : ℝ)
    (y : Space) (h : ℝ) (u : Space) (he : 0 < ε) (hh : h ∈ Set.Ioo (0:ℝ) 1) :
    (tests s K).Mem w.val (modelTests ε σ y h u) :=
  member_of_fold _ _ _ _ (w.property _ (premise_mem w.val ε σ y h u he hh)) _
    (List.mem_map_of_mem (List.mem_finRange K))

end
end AlpogeBuckmaster.Translation.CellReduction.Model
