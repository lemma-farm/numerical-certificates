import Translation.InstanceDataReductionNativeInputs
import Translation.PairSurrogatePacked

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates Breakdown.CertCell Breakdown.CellLayerSystem
open CellCalculus PairSurrogate.Native
noncomputable section

variable (s : Reduction.Layout n width c e m) (a : Sources s P)
  (v : InputLayout s a) (w : Tensor P)

/-- The polynomial cell record on the same charged layer as the closed-pin tuple. -/
def InputLayout.unclosed : CellCalculusEntry (v.inputs s a w).D :=
  let B := entries s a v.shells v.offset w
  let D := replayData s a w v.reps B
  (a.cells.forReduction s a.reduction).decode w D (cellMesh s a w v.reps B)

private abbrev PairInputs (k : ℕ) (C : Type) (e m : ℕ) :=
  (Σ D : CellLayerData k C e m, CellCalculusEntry D) × Instance.InstanceData k C e m × ℝ

private def pairBudget (x : PairInputs k C e m) : Prop :=
  let D := x.1.1
  let R := x.1.2
  ∃ ePair : Fin D.mesh.count → ℝ, InstancePair.IsPairSurrogate D R x.2.1.actuatorModes ePair ∧
    (∑ K, R.kappaCost K) + ∑ K, ePair K ≤ x.2.2

private theorem pairInputs_eq :
    let I := v.inputs s a w
    let B := entries s a v.shells v.offset w
    let D := replayData s a w v.reps B
    let l := a.cells.forReduction s a.reduction
    let same := cellMesh s a w v.reps B
    let N := ReductionNumbers.decode s.base (Reduction.root s (a.data w)) v.globalError w
    ((⟨I.D, I.R⟩, I.X, I.N.globalError) : PairInputs (parameters s) (Fin c) e m) =
      (⟨l.withCharges w D same, l.decodeWithPins w D same⟩, instanceData s (a.data w), N.globalError) := by
  dsimp only [InputLayout.inputs]

set_option maxHeartbeats 500000 in
/-- The replay budget uses the charged layer, closed-pin calculus and global allowance
projected by the native tuple. -/
theorem InputLayout.pair_budget_of_record
    (h :
      let B := entries s a v.shells v.offset w
      let D := replayData s a w v.reps B
      let l := a.cells.forReduction s a.reduction
      let N := ReductionNumbers.decode s.base (Reduction.root s (a.data w)) v.globalError w
      RecordBudget l D w (cellMesh s a w v.reps B) (instanceData s (a.data w)) N.globalError) :
    let I := v.inputs s a w
    ∃ ePair : Fin I.D.mesh.count → ℝ, InstancePair.IsPairSurrogate I.D I.R I.X.actuatorModes ePair ∧
      (∑ K, I.R.kappaCost K) + ∑ K, ePair K ≤ I.N.globalError := by
  intro I
  change pairBudget (⟨I.D, I.R⟩, I.X, I.N.globalError)
  exact Eq.mp (congrArg pairBudget (pairInputs_eq s a v w).symm) h

/-- The cost bound on the replayed cell record transfers to the input tuple. -/
theorem InputLayout.kappa_nonneg_of_record
    (h :
      let B := entries s a v.shells v.offset w
      let D := replayData s a w v.reps B
      let l := a.cells.forReduction s a.reduction
      let same := cellMesh s a w v.reps B
      let Q := l.withCharges w D same
      let R : CellCalculusEntry Q := l.decodeWithPins w D same
      ∀ K : Fin Q.mesh.count, 0 ≤ R.kappaCost K) :
    let I := v.inputs s a w
    ∀ K : Fin I.D.mesh.count, 0 ≤ I.R.kappaCost K := by
  intro I
  let nonnegative (x : PairInputs (parameters s) (Fin c) e m) : Prop :=
    ∀ K : Fin x.1.1.mesh.count, 0 ≤ x.1.2.kappaCost K
  change nonnegative (⟨I.D, I.R⟩, I.X, I.N.globalError)
  exact Eq.mp (congrArg nonnegative (pairInputs_eq s a v w).symm) h

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
