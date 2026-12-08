import Translation.CoefficientEnclosurePackedConditions
import Breakdown.CertCell.InstanceSmooth

namespace AlpogeBuckmaster.Translation.WeightEnclosure

open Breakdown Breakdown.CellCert.GivenFields Breakdown.CertCell.Instance
open scoped ContDiff

theorem scalarEval_derivatives_of_joins {P : ChartParams} (hP : IsChartParams P)
    {S : ChartScalar} (hS : IsJoinedScalar 2 S) {tStar : ℝ} (hc : IsConstantCore tStar S)
    (hd : S.decay = 0) {y : Space} (hy : y ≠ 0) :
    ∃ b : ScalarCellIndex S, b.InClosure P y ∧ S.eval P y = (b.jet P).value y ∧
      fderiv ℝ (S.eval P) y = fderiv ℝ (b.jet P).value y ∧
      iteratedFDeriv ℝ 2 (S.eval P) y = iteratedFDeriv ℝ 2 (b.jet P).value y :=
  scalarEval_derivatives_at_incident_cell hP.L0_pos hS hy
    (scalarSmoothOfJoins P S tStar hP hS hc hd).contDiffAt

/-- info: 'AlpogeBuckmaster.Translation.WeightEnclosure.scalarEval_derivatives_of_joins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalarEval_derivatives_of_joins

end AlpogeBuckmaster.Translation.WeightEnclosure

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure

open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance Breakdown.CertCell.InstanceSplit
open NumericalCertificates ComplexNode ModeCoverLabels ModeCover
open scoped ContDiff

theorem packedDerivativeCoefficients_of_joins (s : WeightEnclosure.Layout width c e m)
    (b : WeightEnclosure.BoundLayout width e m) (w : Tensor (CVec width))
    (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (q : Fin k → ℝ) (ι : ℤ × ℤ) (p : ℝ × ℝ)
    (valid : IsWeightValues (WeightEnclosure.decodeWeights s w)) :
    let V := WeightEnclosure.withWeightBounds s b w D ef mf
    (∀ j, 0 ≤ ((V.pieces q).epsP j).speed (planePoint p)) →
    (∀ j, 0 ≤ ((V.pieces q).muP j).speed (planePoint p)) →
    CoefficientsLE (packedDerivativeCoefficients s b w D ef mf q ι p)
      (ModeCoefficients.ofPieces (V.pieces q) (V.cert.period q) (V.bounds q)
        V.cert.weightFn V.azimuthOrder ι p) := by
  let W := WeightEnclosure.decodeWeights s w
  refine packedDerivativeCoefficients_lower s b w D ef mf q ι p valid ?_ ?_
  · intro i
    exact (scalarSmoothOfJoins W.chart (W.strainWeight i) W.centralRadius valid.chart_valid
      (valid.strain_joined i) (valid.strain_core i) (valid.strain_decay i)).contDiffAt
  · intro i
    exact (scalarSmoothOfJoins W.chart (W.vorticityWeight i) W.centralRadius valid.chart_valid
      (valid.vorticity_joined i) (valid.vorticity_core i) (valid.vorticity_decay i)).contDiffAt

/-- info: 'AlpogeBuckmaster.Translation.CoefficientEnclosure.packedDerivativeCoefficients_of_joins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packedDerivativeCoefficients_of_joins

theorem CoverChecks.packed_sound_of_joins (W : WeightEnclosure.Layout width c e m)
    (B : WeightEnclosure.BoundLayout width e m) (w : Tensor (CVec width))
    (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (s : Layout e m) (cls : s.Bucket → Fin c)
    (A : CoverData (WeightEnclosure.withWeightBounds W B w D ef mf) s)
    (checks : CoverChecks w (WeightEnclosure.withWeightBounds W B w D ef mf) s cls A
      (CoverSamples.packed W B w D ef mf s cls A))
    (links : LabelLinks (WeightEnclosure.withWeightBounds W B w D ef mf) s cls)
    (valid : IsWeightValues (WeightEnclosure.decodeWeights W w)) :
    let V := WeightEnclosure.withWeightBounds W B w D ef mf
    (∃ epsSup epsGradSup ratio : ℝ, ∀ q ∈ V.cert.params,
      EnclosureAdmissibleClauses (V.pieces q) (V.cert.period q) (V.bounds q) V.given V.givenHess
        epsSup epsGradSup ratio) →
    CoefficientConditions V (A.decode cls) := by
  let weights := WeightEnclosure.decodeWeights W w
  refine CoverChecks.packed_sound W B w D ef mf s cls A checks links valid ?_ ?_
  · intro i
    exact scalarSmoothOfJoins weights.chart (weights.strainWeight i) weights.centralRadius
      valid.chart_valid (valid.strain_joined i) (valid.strain_core i) (valid.strain_decay i)
  · intro i
    exact scalarSmoothOfJoins weights.chart (weights.vorticityWeight i) weights.centralRadius
      valid.chart_valid (valid.vorticity_joined i) (valid.vorticity_core i) (valid.vorticity_decay i)

/-- info: 'AlpogeBuckmaster.Translation.CoefficientEnclosure.CoverChecks.packed_sound_of_joins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CoverChecks.packed_sound_of_joins

end AlpogeBuckmaster.Translation.CoefficientEnclosure
