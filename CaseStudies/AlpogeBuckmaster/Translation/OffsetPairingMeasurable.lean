import Translation.OffsetEnclosurePairChecks
import Translation.AdjointFieldMeasurable

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode MeasureTheory Breakdown
open InstantiationCandidate (Layout)
noncomputable section

theorem coefficientAt_measurable (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (f : TensorMap (FieldInputs s) [Vec 3]) :
    Measurable (fun z : ℝ × Space => coefficientAt s w f z.1 z.2) :=
  AdjointDefectEnclosure.vectorProgram_measurable f w (fun _ => 0)

private theorem density_measurable (s : Layout n) (m : ℕ) (v : (candidate s m).witness)
    (j : Fin (count s)) (hj : (shiftLayout s).adjoint j = true) (f : TensorMap (FieldInputs s) [Vec 3])
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs u.val) :
    Measurable fun z : ℝ × Space => inner ℝ (coefficientAt s (baseData s m v.val) f z.1 z.2)
      (sampledAdjoint s (baseData s m v.val) j z.1 z.2) := by
  let data := AdjointCandidate.adjointData s.base (adjointPrefix s (baseData s m v.val))
  have h := adjointAgreement s m v j hj agree
  have hm := AdjointEnclosure.adjoint_measurable (adjointLayout s) data j h
  exact (coefficientAt_measurable s _ f).inner hm

attribute [local irreducible] coefficientAt sampledAdjoint baseData Region.Mem withPairs candidate

/-- All integrability and measurability hypotheses of the ball pairing follow
from its finite evaluator and the checked polynomial and error slots. -/
def pairingChecks_of_packed (s : Layout n) (m : ℕ)
    (field : Coefficient (count s) → TensorMap (FieldInputs s) [Vec 3])
    (w : (withPairs s m field).witness) (j : Fin (count s)) (a : Coefficient (count s))
    (hj : (shiftLayout s).adjoint j = true) (ha : a ∈ coefficientRows (count s))
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (f : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs f.val) :
    PairingChecks m (profile s (baseData s m w.val)).matchRadius
      (frameTerm s (baseData s m w.val) j a - pairingValue s m w.val j a 0)
      (pairingValue s m w.val j a 1) (coefficientAt s (baseData s m w.val) (field a))
      (sampledAdjoint s (baseData s m w.val) j) := by
  have hv : (withoutPairs s m field w).val = w.val := rfl
  have density := density_measurable s m (withoutPairs s m field w) j hj (field a) agree
  rw [hv] at density
  exact pairingChecks_of_witness s m field w j a hj ha agree density

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
