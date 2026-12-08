import Translation.CoefficientEnclosureConditions
import Translation.CoefficientEnclosureWeightDerivatives

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance Breakdown.CertCell.InstanceSplit
open NumericalCertificates ComplexNode ModeCoverLabels ModeCover
open WeightEnclosure (BoundLayout decodeWeights withWeightBounds)
open scoped ContDiff
noncomputable section

/-- Coefficient sample arrays for the actual decoded cell model. The resolved
and setwise computations use the same weight slots and derivative programs. -/
def CoverSamples.packed (W : WeightEnclosure.Layout width c e m) (B : BoundLayout width e m)
    (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (s : Layout e m) (cls : s.Bucket → Fin c)
    (A : CoverData (withWeightBounds W B w D ef mf) s) :
    CoverSamples (withWeightBounds W B w D ef mf) s A where
  floor i q p := pointModeCoefficients (packedLowPointCoefficients W B w D ef mf q (A.bounds cls i) p)
  resolved _ q ι p := packedDerivativeCoefficients W B w D ef mf q ι p

/-- The cover checks may read the entire parent tensor while the weight decoder reads its projected block. -/
theorem CoverChecks.packed_sound {parent : Tensor P} (W : WeightEnclosure.Layout width c e m) (B : BoundLayout width e m)
    (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (s : Layout e m) (cls : s.Bucket → Fin c)
    (A : CoverData (withWeightBounds W B w D ef mf) s)
    (checks : CoverChecks parent (withWeightBounds W B w D ef mf) s cls A (CoverSamples.packed W B w D ef mf s cls A))
    (links : LabelLinks (withWeightBounds W B w D ef mf) s cls)
    (valid : IsWeightValues (decodeWeights W w))
    (smoothD : ∀ i, ContDiff ℝ 2 (((decodeWeights W w).strainWeight i).eval (decodeWeights W w).chart))
    (smoothZ : ∀ i, ContDiff ℝ 2 (((decodeWeights W w).vorticityWeight i).eval (decodeWeights W w).chart)) :
    let V := withWeightBounds W B w D ef mf
    (∃ epsSup epsGradSup ratio : ℝ, ∀ q ∈ V.cert.params,
      EnclosureAdmissibleClauses (V.pieces q) (V.cert.period q) (V.bounds q) V.given V.givenHess
        epsSup epsGradSup ratio) →
    CoefficientConditions V (A.decode cls) := by
  intro V enclosed
  obtain ⟨epsSup,epsGradSup,ratio,enclosed⟩ := enclosed
  have eSpeed (q : ModeCover.Parameter V) (y : Space) (i : Fin e) : 0 ≤ ((V.pieces q).epsP i).speed y :=
    (norm_nonneg _).trans ((enclosed q q.property).epsSpeed_ge i 0 0 y)
  have mSpeed (q : ModeCover.Parameter V) (y : Space) (i : Fin m) : 0 ≤ ((V.pieces q).muP i).speed y :=
    (norm_nonneg _).trans ((enclosed q q.property).muSpeed_ge i 0 0 y)
  apply checks.sound_lower links
  · intro i q p
    exact packedLowPointCoefficients_lower W B w D ef mf q (A.bounds cls i) p valid
      ((smoothD _).contDiffAt) ((smoothZ _).contDiffAt) (eSpeed q _) (mSpeed q _)
  · intro K q ι p
    exact packedDerivativeCoefficients_lower W B w D ef mf q ι p valid
      (fun i => (smoothD i).contDiffAt) (fun i => (smoothZ i).contDiffAt) (eSpeed q _) (mSpeed q _)

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
