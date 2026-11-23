import Translation.AdjointShape
import Translation.DecodedProfileEval

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates RealNode ProfileField
open Breakdown Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
noncomputable section

private theorem packed_zero (w : Tensor (Vec n)) (a : Fin n) :
    ShiftEnclosure.packedEntry w 0 a.val = w (vecCoord a) := by
  unfold ShiftEnclosure.packedEntry
  rw [Nat.zero_add]
  exact dite_eq_left a.isLt

private theorem prefix_entry (c : Chart) (rs : List Member) (off : ℕ) (w : Tensor (Vec n))
    (a : ℕ) (ha : a < common c) :
    ShiftEnclosure.packedEntry ((AdjointShape.fieldView c rs off (.here : Slot [Vec n] _)).eval
      (.cons w .nil)) 0 a = vectorEntry w a := by
  have hd : a < (ProfileField.Data c rs).shape.head! :=
    ha.trans_le (Nat.le_add_right _ _)
  refine (packed_zero _ ⟨a,hd⟩).trans ?_
  have value := AdjointShape.fieldView_entry c rs off w ⟨a,hd⟩
  rw [ite_eq_left ha] at value
  exact value

private theorem shared_entry (s : AdjointShape.Layout k) (v : Tensor (AdjointShape.Data s))
    (i : Fin k) (a : ℕ) (ha : a < common s.chart) :
    ShiftEnclosure.packedEntry (AdjointShape.fieldData s v i) 0 a =
      ShiftEnclosure.packedEntry (AdjointShape.chartData s v) 0 a :=
  (prefix_entry s.chart (s.members i) (s.offset i) v a ha).trans
    (prefix_entry s.chart [] (common s.chart) v a ha).symm

private theorem shared_steps (s : AdjointShape.Layout k) (v : Tensor (AdjointShape.Data s)) (i : Fin k) :
    stepData s.chart (s.members i) (AdjointShape.fieldData s v i) =
      stepData s.chart [] (AdjointShape.chartData s v) := by
  funext u
  let a : Fin (StepPhase.Data s.chart.stepCells s.chart.stepDegree).shape.head! := u 0
  have eq : u = vecCoord a := by
    funext j
    exact Fin.cases rfl (fun j => Fin.elim0 j) j
  have ha : a.val < common s.chart := by
    have := a.isLt
    unfold common header
    omega
  have hf : a.val < (ProfileField.Data s.chart (s.members i)).shape.head! :=
    ha.trans_le (Nat.le_add_right _ _)
  have hc : a.val < (ProfileField.Data s.chart []).shape.head! :=
    ha.trans_le (Nat.le_add_right _ _)
  rw [eq]
  exact (stepData_entry s.chart (s.members i) _ a ⟨a.val,hf⟩ rfl).trans <|
    (packed_zero _ ⟨a.val,hf⟩).symm.trans <| (shared_entry s v i a.val ha).trans <|
    (packed_zero _ ⟨a.val,hc⟩).trans (stepData_entry s.chart [] _ a ⟨a.val,hc⟩ rfl).symm

private theorem shared_shape (s : AdjointShape.Layout k) (v : Tensor (AdjointShape.Data s)) (i : Fin k) :
    shapeParams s.chart (s.members i) (AdjointShape.fieldData s v i) = (AdjointShape.decode s v).params := by
  let c := s.chart
  let w := AdjointShape.fieldData s v i
  let t := AdjointShape.chartData s v
  let m := (StepPhase.Data c.stepCells c.stepDegree).shape.head!
  have entry (a : ℕ) (ha : a < common c) := shared_entry s v i a ha
  have phase : decodedBasePhase c (s.members i) w = decodedBasePhase c [] t := by
    change logPhase (ShiftEnclosure.packedEntry w 0 m) (ShiftEnclosure.packedEntry w 0 (m+1)) =
      logPhase (ShiftEnclosure.packedEntry t 0 m) (ShiftEnclosure.packedEntry t 0 (m+1))
    rw [entry m (by dsimp only [common, header, m]; omega),
      entry (m+1) (by dsimp only [common, header, m]; omega)]
  have edge : originEdge c (s.members i) w = originEdge c [] t :=
    entry (header c) (by unfold common; omega)
  have coeff : originCoefficients c (s.members i) w = originCoefficients c [] t := by
    unfold originCoefficients
    apply Finset.sum_congr rfl
    intro a _
    have ha : a.val < c.originDegree+1 := a.isLt
    have value := entry (header c+1+a.val) (by unfold common; omega)
    apply congrArg (Polynomial.monomial a.val)
    simpa only [ShiftEnclosure.packedEntry, Nat.zero_add] using value
  change shapeParams c (s.members i) w = shapeParams c [] t
  unfold shapeParams
  rw [shared_steps s v i, phase, edge, coeff]

/-- Zero parameter input evaluates the same adjoint and common chart decoded by the paper entry. -/
theorem adjoint_evaluate (s : AdjointShape.Layout k) (v : Tensor (AdjointShape.Data s)) (i : Fin k)
    (agree : ProfileField.AgreesWithPaper s.chart (s.members i) (AdjointShape.fieldData s v i))
    (σ : ℝ) (y : Space) (j : Fin 3) :
    ((ProfileField.evaluate s.chart (s.members i)).eval (.cons (AdjointShape.fieldData s v i)
      (.cons (fun _ => 0) (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get
      .here (vecCoord j) = shapeInfoField (AdjointShape.decode s v).params ((AdjointShape.decode s v).field i) σ y j := by
  rw [agree (fun _ => 0) σ y j]
  have motion : movedShapeParams s.chart (s.members i) (AdjointShape.fieldData s v i) (fun _ => 0) =
      shapeParams s.chart (s.members i) (AdjointShape.fieldData s v i) := by
    simp [movedShapeParams, movedParams, phaseRate, shapeParams]
  rw [motion, shared_shape s v i]
  rfl

end
end AlpogeBuckmaster.Translation.AdjointEnclosure
