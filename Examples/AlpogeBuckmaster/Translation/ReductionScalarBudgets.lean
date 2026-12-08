import Certificate.ReductionScalarBudgets
import Translation.DefectBudgetCandidate
import Translation.ReductionScalars

namespace AlpogeBuckmaster.Translation.ReductionScalarBudgets

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CellReduction.Instantiation
open Breakdown.CellLayerSystem
open ReductionAdjoint (Layout parameters)
open private one from Translation.AppendBlock
noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (ReductionScalars.Data s) :=
  AppendBlock.baseData 2 w

def baseWitness (s : Layout n) (w : (certificate s).witness) : (ReductionScalars.certificate s).witness :=
  DefectBudgetCandidate.baseWitness _ (shapeView s) _ w

theorem shapeView_eval (s : Layout n) (w : Tensor (Data s)) :
    DefectBudgetCandidate.shapeData (ReductionScalars.shape s) (shapeView s) w =
      ReductionScalars.shapeData s (baseData s w) := by
  unfold DefectBudgetCandidate.shapeData shapeView ReductionScalars.shapeData
    CertificateScalarsAssembly.shapeData ActuatorEnergyCandidate.shapeData ActuatorEnergyCandidate.shapeInput
  rw [TensorMap.pipeMaps_eval, one ((AppendBlock.prefixMap _ 8).eval _),
    TensorMap.pipeMaps_eval, one ((AppendBlock.prefixMap (ReductionScalars.width s) _).eval _)]
  rfl

/-- The defect bounds are installed on the actual linked defect field. -/
def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :=
  let E := ReductionScalars.decodedData s (baseData s w) reps D count B
  {E with cert := DefectBudgetCandidate.withBounds w E.cert}

theorem defectSizePass (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s))
    (admit : ∀ ε : ℝ, 0 < ε → ∃ xs,
      (ReductionScalars.certificate s).premise.Mem (baseData s w.val) (.cons (fun _ => ε) xs))
    (q : Fin (parameters s) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    let d := (decodedData s w.val reps D count B).cert
    allPositive [[], [], [], []] ((CertificateScalars.defectSize _).eval (CertificateScalars.defectSizeArgsFor d q 0 ε)) := by
  have pass := DefectBudgetCandidate.defectSizePass (ReductionScalars.shape s) (shapeView s)
    (ReductionScalars.certificate s) w (ReductionScalars.coreData s (baseData s w.val) reps D count B)
    admit q ε hε
  rw [shapeView_eval] at pass
  exact pass


end
end AlpogeBuckmaster.Translation.ReductionScalarBudgets
