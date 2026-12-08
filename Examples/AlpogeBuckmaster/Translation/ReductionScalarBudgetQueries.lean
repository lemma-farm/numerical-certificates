import Translation.ReductionScalarBudgets
import Translation.ReductionScalarsChecks

namespace AlpogeBuckmaster.Translation.ReductionScalarBudgets
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open ReductionAdjoint (Layout parameters)
noncomputable section

attribute [local irreducible] Region.Mem

/-- A positive slack with zero auxiliary test seeds is always admitted. -/
theorem positive_slack_admitted (s : Layout n) (w : Tensor (ReductionScalars.Data s))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ xs, (ReductionScalars.certificate s).premise.Mem w (.cons (fun _ => ε) xs) := by
  let tail : Tuple Tensor (List.tail (Tests s)) :=
    .cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))))
  let xs : Tuple Tensor (Tests s) := .cons (fun _ => ε) tail
  have h : (ReductionScalars.certificate s).premise.Mem w xs :=
    ReductionScalars.premise_of_pos s w xs (fun _ => hε)
  exact ⟨tail,h⟩

theorem defectSizePass_of_witness (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s))
    (q : Fin (parameters s) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    let d := (decodedData s w.val reps D count B).cert
    allPositive [[], [], [], []] ((CertificateScalars.defectSize _).eval (CertificateScalars.defectSizeArgsFor d q 0 ε)) :=
  defectSizePass s w reps D count B (positive_slack_admitted s (baseData s w.val)) q ε hε

end
end AlpogeBuckmaster.Translation.ReductionScalarBudgets
