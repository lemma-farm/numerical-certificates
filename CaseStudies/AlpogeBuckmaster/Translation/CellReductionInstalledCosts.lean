import Translation.CellReductionRecord
import Translation.CellBoxReplayErrors
import Translation.InstanceDataReductionEvalArgs
import Translation.InstanceDataReductionModel

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CertCell.CellCalculus
open CellCalculusRecord (FiniteLayout projection_tuple)
open private polynomialInput_read from Translation.InstanceDataReductionEvalArgs
open private read_pipe from Translation.CellReduction
noncomputable section

open InstanceData.Reduction (Layout parameters rowLayout) in
abbrev Record (s : Layout n width c e m) (extra : ℕ) :=
  FiniteLayout (Data s extra) (rowLayout s).rowShift (parameters s)

def installedModel (s : InstanceData.Reduction.Layout n width c e m) (extra : ℕ) :
    TensorMap [Data s extra] [InstanceModel.Data s.model] :=
  (reductionInput s extra).pipeMaps (InstanceData.Reduction.polynomialInput s)

theorem installedModel_eq (s : InstanceData.Reduction.Layout n width c e m) (extra : ℕ)
    (w : Tensor (Data s extra)) : read (installedModel s extra) w =
      InstanceData.Reduction.polynomialData s (read (reductionInput s extra) w) := by
  rw [installedModel, read_pipe]
  exact polynomialInput_read s _

def installedCosts (s : InstanceData.Reduction.Layout n width c e m) (extra : ℕ) (l : Record s extra) :
    Record s extra :=
  { l with modelErrors := fun K => (installedModel s extra).pipeMaps (CellBoxReplay.errorValues s.model K) }

def parameterDomain (P : TensorTy) (k : ℕ) : Region P [Vec k] := ⟨[], .ret .nil⟩

abbrev installedRecord (s : InstanceData.Reduction.Layout n width c e m) (extra : ℕ) (l : Record s extra) :=
  (installedCosts s extra l).forReduction s (reductionInput s extra)

def installedData (s : InstanceData.Reduction.Layout n width c e m) (extra : ℕ) (w : Tensor (Data s extra))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (InstanceData.Reduction.parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (InstanceData.Reduction.parameters s)) :=
  InstanceData.Reduction.decodedData s (read (reductionInput s extra) w) reps D count B

theorem installedMesh (s : InstanceData.Reduction.Layout n width c e m) (extra : ℕ) (l : Record s extra)
    (w : Tensor (Data s extra)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (InstanceData.Reduction.parameters s) (Fin c) e m) (count : D.mesh.count = n) (B : ReductionEntries (InstanceData.Reduction.parameters s)) :
    (installedRecord s extra l).toLayout.mesh w = (installedData s extra w reps D count B).mesh :=
  (installedCosts s extra l).reductionMesh s (reductionInput s extra) w reps D count B

set_option maxHeartbeats 850000 in
theorem installedModelError_eq (s : InstanceData.Reduction.Layout n width c e m) (extra : ℕ)
    (w : Tensor (Data s extra)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (InstanceData.Reduction.parameters s) (Fin c) e m) (count : D.mesh.count = n) (B : ReductionEntries (InstanceData.Reduction.parameters s)) (K : Fin n) :
    InstanceModel.errors s.model (read (installedModel s extra) w) K =
      (installedData s extra w reps D count B).modelErrors K := by
  rw [installedModel_eq]
  cases D
  dsimp only at count
  subst n
  rfl

set_option maxHeartbeats 850000 in
theorem installedErrorValues_eq (s : InstanceData.Reduction.Layout n width c e m) (extra : ℕ)
    (l : Record s extra) (w : Tensor (Data s extra)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (InstanceData.Reduction.parameters s) (Fin c) e m) (count : D.mesh.count = n) (B : ReductionEntries (InstanceData.Reduction.parameters s)) (K : Fin n) :
    let d := installedData s extra w reps D count B
    let same := installedMesh s extra l w reps D count B
    ((installedRecord s extra l).modelErrors K).eval (.cons w .nil) =
      .cons (CellBoxReplay.errorVector (d.modelErrors (K.cast (congrArg CellMesh.count same)))) .nil := by
  intro d same
  change (((installedModel s extra).pipeMaps (CellBoxReplay.errorValues s.model K)).eval (.cons w .nil)) =
    .cons (CellBoxReplay.errorVector (d.modelErrors K)) .nil
  rw [TensorMap.pipeMaps_eval, projection_tuple]
  change (CellBoxReplay.errorValues s.model K).eval (.cons (read (installedModel s extra) w) .nil) = _
  rw [CellBoxReplay.errorValues_eval, installedModelError_eq s extra w reps D count B K]

end
end AlpogeBuckmaster.Translation.CellReduction
