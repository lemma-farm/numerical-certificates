import Translation.WeightEnclosureAdmissible
import Translation.WeightEnclosureFlipFamilies

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
noncomputable section

/-- The continuum fields refer to one decoded data record and one set of
coercivity numbers. Only the numerical presenters and coefficient checks
are still required by this assembly theorem. -/
theorem continuum_of_checks (s : Layout width c e m) (b : BoundLayout width e m) (idx : FlipIndex b)
    (flipped : (flipCertificate b idx).witness)
    (p : EnclosurePrograms P k e m) (w : (enclosureCertificate s b p).witness)
    (D : CellLayerData k (Fin c) e m) (X : Instance.InstanceData k (Fin c) e m) (N : CoerciveNumbers)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (read : PresentsEnclosure p w.val (withWeightBounds s b flipped.val D ef mf) N)
    (coefficient : ∃ E : CoefficientEntry (Fin c) e m,
      CoefficientConditions (withWeightBounds s b flipped.val D ef mf) E) :
    ContinuumConditionsGiven (withWeightBounds s b flipped.val D ef mf) X :=
  ⟨⟨N.epsSup,N.epsGradSup,N.ratio,enclosure_admissible s b p w flipped.val D N ef mf read⟩,
    fun q _ => valuesFlip_of_witness s b idx flipped D ef mf q,coefficient⟩

end
end AlpogeBuckmaster.Translation.WeightEnclosure
