import Certificate.ModeCoverWeightLabels
import Certificate.WeightEnclosureReduction

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative

open NumericalCertificates Breakdown.CertCell InstanceData

/-- Check the cover dictionaries against the same catalog as the cumulative
weight certificate. This row is independent of the packed numeric inputs. -/
abbrev labelCheck (s : Reduction.Layout n width c e m) (reps : Finset Label)
    (cover : ModeCoverLabels.Layout e m) : Region P T :=
  LabelAlignment.check s.weights.weights (harmonicCatalog s reps) ProfileKey.azimuthOrder cover

end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
