import Translation.InstanceScalarsAnalytic
import Translation.ReductionScalarBudgetQueries
import Translation.ReductionDefectEnergy

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellReduction.Instantiation
open Breakdown.CellLayerSystem MeasureTheory
open scoped ENNReal
open InstanceData.Reduction (Layout parameters)
open private root_aligned from Translation.InstanceScalarsNontrivial
noncomputable section

section
variable (s : Layout n width c e m) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
  (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n)
  (B : ReductionEntries (parameters s))

/-- The extra defect budget must keep the original scalar candidate and read the caps used by the instance. -/
structure DefectBudgetAgreement (v : Tensor (ReductionScalarBudgets.Data s.base)) : Prop where
  base_eq : ReductionScalarBudgets.baseData s.base v = projectedData s w.val
  defect : ∀ q ∈ (decodedData s w reps D count B).cert.params,
    (decodedData s w reps D count B).cert.defectBound q =
    (AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s.base) v) (vecCoord 0)
  rows : ∀ q ∈ (decodedData s w reps D count B).cert.params,
    (decodedData s w reps D count B).cert.defectRowBound q =
    (AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s.base) v) (vecCoord 1)

def budgetData (v : Tensor (ReductionScalarBudgets.Data s.base)) :=
  ReductionScalarBudgets.decodedData s.base v reps (reductionSeed s w D count) (reductionSeed_count s w D count) B

private theorem budget_cert (v : Tensor (ReductionScalarBudgets.Data s.base))
    (same : DefectBudgetAgreement s w reps D count B v) :
    (budgetData s w reps D count B v).cert =
      DefectBudgetCandidate.withBounds v
        (CertificateScalars.installData (shape s) (rawShape s w.val) (decodedData s w reps D count B)).cert := by
  unfold budgetData ReductionScalarBudgets.decodedData
  rw [same.base_eq, projected_install]

theorem budget_params (v : Tensor (ReductionScalarBudgets.Data s.base))
    (same : DefectBudgetAgreement s w reps D count B v) :
    (budgetData s w reps D count B v).cert.params = (decodedData s w reps D count B).cert.params := by
  rw [budget_cert s w reps D count B v same]
  exact installed_params_eq s w reps D count B

theorem budget_defect (v : Tensor (ReductionScalarBudgets.Data s.base))
    (same : DefectBudgetAgreement s w reps D count B v) :
    (budgetData s w reps D count B v).cert.defect = (decodedData s w reps D count B).cert.defect := by
  rw [budget_cert s w reps D count B v same]
  exact installed_defect_eq s w reps D count B

private theorem size_args (v : Tensor (ReductionScalarBudgets.Data s.base))
    (same : DefectBudgetAgreement s w reps D count B v) (q : Fin (parameters s) → ℝ)
    (hq : q ∈ (decodedData s w reps D count B).cert.params) (ε : ℝ) :
    CertificateScalars.defectSizeArgsFor (budgetData s w reps D count B v).cert q 0 ε =
      CertificateScalars.defectSizeArgsFor (decodedData s w reps D count B).cert q 0 ε := by
  rw [budget_cert s w reps D count B v same]
  let E := decodedData s w reps D count B
  let sh := shape s
  let a := rawShape s w.val
  let b := ReductionScalars.baseShape s.base (rootWitness s w).val
  let cap := AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s.base) v
  let arg (d r : ℝ) (u : Tensor (ShapeCandidate.Data sh)) :
      Tuple Tensor [R0, R0, R0, Vec (parameters s), R0, R0, R0, R0, R0, R0] :=
    Tuple.cons (a := R0) (fun _ => d) (.cons (fun _ => r)
      (.cons (fun _ => CertificateScalars.value sh a .defectMax)
        (.cons (a := Vec (parameters s)) (fun _ => (0 : ℝ))
          (.cons (fun _ => CertificateScalars.value sh u .coerciveL2)
            (.cons (fun _ => CertificateScalars.value sh u .coercivePin)
              (.cons (fun _ => CertificateScalars.value sh u .rowBound)
                (.cons (fun _ => CertificateScalars.value sh u .gapSize)
                  (.cons (fun _ => CertificateScalars.value sh a .sizeBound)
                    (.cons (fun _ => ε) .nil)))))))))
  change arg (cap (vecCoord 0)) (cap (vecCoord 1)) a =
    arg (E.cert.defectBound q) (E.cert.defectRowBound q) b
  rw [same.defect q hq, same.rows q hq]
  exact congrArg (arg (cap (vecCoord 0)) (cap (vecCoord 1))) (root_aligned s w).symm

attribute [local irreducible] CertificateScalars.defectSize

theorem defect_size (v : (ReductionScalarBudgets.certificate s.base).witness)
    (same : DefectBudgetAgreement s w reps D count B v.val)
    (q : Fin (parameters s) → ℝ) (hq : q ∈ (decodedData s w reps D count B).cert.params)
    (ε : ℝ) (hε : 0 < ε) :
    allPositive [[],[],[],[]] ((CertificateScalars.defectSize _).eval
      (CertificateScalars.defectSizeArgs (decodedData s w reps D count B).cert q ε)) := by
  have pass := ReductionScalarBudgets.defectSizePass_of_witness s.base v reps
    (reductionSeed s w D count) (reductionSeed_count s w D count) B q ε hε
  change allPositive [[],[],[],[]] ((CertificateScalars.defectSize _).eval
    (CertificateScalars.defectSizeArgsFor (budgetData s w reps D count B v.val).cert q 0 ε)) at pass
  rw [size_args s w reps D count B v.val same q hq ε] at pass
  rwa [CertificateScalars.defectSizeArgs, targetGap_eq_zero]

theorem defect_norm (eval : ReductionDefectEnergy.Eval s.base)
    (v : (ReductionDefectEnergy.certificate s.base eval).witness)
    (same : DefectBudgetAgreement s w reps D count B (ReductionDefectEnergy.baseData s.base v.val))
    (evaluates : ReductionDefectEnergy.Evaluates s.base eval v.val (decodedData s w reps D count B).cert) :
    let d := (decodedData s w reps D count B).cert
    ∀ q ∈ d.params, periodLIntegral (fun σ y => ‖d.defect q σ y‖ ^ 2) ≤ ENNReal.ofReal (d.defectBound q ^ 2) := by
  let u := ReductionDefectEnergy.baseData s.base v.val
  let old := (budgetData s w reps D count B u).cert
  let d := (decodedData s w reps D count B).cert
  have params : old.params = d.params := budget_params s w reps D count B u same
  have defect : old.defect = d.defect := budget_defect s w reps D count B u same
  have ready : ReductionDefectEnergy.Evaluates s.base eval v.val old := by
    intro q hq σ hσ
    rw [defect]
    exact evaluates q (params ▸ hq) σ hσ
  have h := ReductionDefectEnergy.defect_l2_of_witness s.base eval v reps (reductionSeed s w D count) (reductionSeed_count s w D count) B ready
  intro d q hq
  have bound := h q (params.symm ▸ hq)
  change periodLIntegral (fun σ y => ‖old.defect q σ y‖ ^ 2) ≤ ENNReal.ofReal (old.defectBound q ^ 2) at bound
  have cap : old.defectBound q = d.defectBound q := (same.defect q hq).symm
  rwa [defect, cap] at bound

end

end
end AlpogeBuckmaster.Translation.InstanceScalars
