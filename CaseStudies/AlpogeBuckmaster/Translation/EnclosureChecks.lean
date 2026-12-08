import Translation.ReductionAdjoint

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative

open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem

/-- The cumulative reduction, instance and enclosure checks on one paper record. -/
structure EnclosureChecks (d : CellLayerData k C e m) (X : Instance.InstanceData k C e m)
    (ν : CoerciveNumbers) (b : ReductionEntries k) : Prop where
  reduction : ReductionAdjoint.Checks d X ν b
  instance_entry : Instance.IsInstanceEntry d X
  mode_class : Bridge.IsModeClass d.cert.symmetries d.azimuthOrder
  enclosure_numbers : ∀ q ∈ d.cert.params,
    InstanceSplit.EnclosureAdmissibleClauses (d.pieces q) (d.cert.period q)
      (d.bounds q) d.given d.givenHess ν.epsSup ν.epsGradSup ν.ratio

end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
