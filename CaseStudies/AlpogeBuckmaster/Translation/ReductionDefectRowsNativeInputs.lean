import Certificate.ReductionDefectRowsNative
import Translation.DefectRowsGeneratorProgram
import Translation.DefectRowsSharedInputs
import Translation.RealRowGramProgramReduction
import Translation.ReductionDefectRowsPacked

namespace AlpogeBuckmaster.Translation.ReductionDefectRowsPacked
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open ReductionAdjoint (Layout)
open ReductionDefectEnergy (parameters evaluatedDefect)
open ShiftEnclosure (vectorTensor)
open private read from Translation.DefectRowsPacked
open private one from Translation.AppendBlock
open private decoded_params from Translation.ReductionDefectEnergy
noncomputable section

private theorem defect_eval (s : Layout n) (eval : ReductionDefectEnergy.Eval s)
    (u : Tensor (ReductionDefectEnergy.Data s)) (q : Fin (parameters s) → ℝ) (t : ℝ) (y : Space) :
    (nativeLayout s eval).defect.eval (.cons (ReductionDefectEnergy.baseData s u) (.cons (fun o => q (o 0))
      (.cons (fun _ => t) (.cons (vectorTensor y) .nil)))) = .cons (vectorTensor (evaluatedDefect s eval u q t y)) .nil := by
  change eval.eval (AdjointDefectEnclosure.sampleArgs (ReductionDefectEnergy.baseData s u) q t y) = _
  rw [one (eval.eval _)]
  congr 1
  funext o
  have coord : vecCoord (o 0) = o := by
    funext i
    fin_cases i
    rfl
  exact congrArg _ coord.symm

set_option maxHeartbeats 600000 in
private theorem native_matches (s : Layout n) (eval : ReductionDefectEnergy.Eval s)
    (u : Tensor (ReductionDefectEnergy.Data s)) (budget : (ReductionScalarBudgets.certificate s).witness)
    (packed : budget.val = ReductionDefectEnergy.baseData s u)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let a := budget.val
    let E := ReductionScalarBudgets.decodedData s a reps D count B
    Instance.IsRowInstance E τ →
    DefectRowsPacked.Matches (D := E) (nativeLayout s eval) a
      (evaluatedDefect s eval u) := by
  intro a E valid
  let v := DefectRows.budgetRowWitness s budget
  have hv : v.val = DefectRows.budgetRowData s a := DefectRows.budgetRowWitness_value s budget
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply funext
    intro o
    have coord : pairCoord (o 0) (o 1) = o := by
      funext i
      fin_cases i <;> rfl
    rw [← coord]
    change ((RealRowGramProgram.reductionGram s).eval (.cons a .nil)).get .here (pairCoord (o 0) (o 1)) = _
    have hGram := RealRowGramProgram.reductionGram_eval s budget reps D count B (o 0) (o 1)
    exact hGram.trans
      (congrArg (fun A => A (o 0) (o 1)) (RealRowGram.finiteGram_eq_fieldPairingMatrix valid.values).symm)
  · exact (DefectRows.budgetMeshRadiusProgram_eval s a OffsetEnclosure.scalarCoord).trans
      (DefectRows.finiteMeshRadius_budget_eq s a reps D count B)
  · exact (DefectRows.budgetRowScaleProgram_eval s a OffsetEnclosure.scalarCoord).trans
      (DefectRows.budgetRowScale_eq s a reps D count B)
  · intro q
    exact (DefectRows.budgetRowBoundProgram_eval s a OffsetEnclosure.scalarCoord).trans
      (DefectRows.budgetRowBound_eq s a reps D count B q)
  · intro q t y
    change (nativeLayout s eval).defect.eval (.cons budget.val (.cons (fun o => q (o 0))
      (.cons (fun _ => t) (.cons (vectorTensor y) .nil)))) = _
    rw [packed]
    exact defect_eval s eval u q t y
  · intro i t y
    have shared : ((DefectRows.budgetRowInput s).eval (.cons a .nil)).get .here = v.val := by
      rw [DefectRows.budgetRowInput_eval, hv]
      rfl
    have sample := DefectRowsGeneratorProgram.fromRowData_eval (rowLayout s) (DefectRows.budgetRowInput s)
      a v shared i t y
    dsimp only at sample
    rw [hv] at sample
    unfold DefectRows.budgetRowData at sample
    rw [ReductionScalars.shapeData_eq] at sample
    exact sample

private theorem budgetValue (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree : ℕ)
    (w : (ReductionDefectPairing.certificate s eval degree).witness) :
    (ReductionDefectPairing.budgetWitness s eval degree w).val =
      ReductionDefectEnergy.baseData s (ReductionDefectPairing.baseWitness s eval degree w).val := rfl

set_option maxHeartbeats 500000 in
private theorem nativeLinked (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree : ℕ)
    (parent : (ReductionDefectPairing.certificate s eval degree).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let u := (ReductionDefectPairing.baseWitness s eval degree parent).val
    let a := ReductionDefectEnergy.baseData s u
    let E := ReductionScalarBudgets.decodedData s a reps D count B
    Instance.IsRowInstance E τ →
    DefectRowsPacked.Matches (D := E) (nativeLayout s eval) a (evaluatedDefect s eval u) := by
  intro u a E valid
  exact native_matches s eval u (ReductionDefectPairing.budgetWitness s eval degree parent)
    (budgetValue s eval degree parent) reps D count B valid

private theorem nativeRange (s : Layout n) (eval : ReductionDefectEnergy.Eval s)
    (energy : (ReductionDefectEnergy.certificate s eval).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let E := ReductionScalarBudgets.decodedData s (ReductionDefectEnergy.baseData s energy.val) reps D count B
    Set.range (ReductionDefectEnergy.parameter s energy.val) = E.cert.params := by
  intro E
  exact (ReductionDefectEnergy.parameter_surjective s eval energy E.cert).trans
    (decoded_params s energy.val reps D count B E.cert).symm

end
end AlpogeBuckmaster.Translation.ReductionDefectRowsPacked
