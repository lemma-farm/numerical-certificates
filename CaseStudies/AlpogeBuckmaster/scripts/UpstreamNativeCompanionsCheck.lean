import UpstreamCellFourier
import Breakdown.CertCell.InstanceSmooth
import Translation.InstanceDataReductionNativeCompanionsCover

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance
open FourierReference
open scoped ContDiff

/-- The pinned analytic theorems supply the reference and scalar replay used by
native cover checks. -/
theorem coverReplay_of_pinned : CoverReplay c e m where
  regularity := ProfileField.givenJets_model_valid
  agree := ProfileField.agreesWithPaper_of_witness
  hessian := fun c rs w =>
    let f := witness_cellFourier c rs w
    ⟨(witness_velocitySymmetries c rs w).1, f.1, f.2.1, f.2.2.1, f.2.2.2,
      witness_differentiableKeys c rs w⟩
  smooth := fun W h =>
    ⟨fun i => scalarSmoothOfJoins W.chart (W.strainWeight i) W.centralRadius h.chart_valid
      (h.strain_joined i) (h.strain_core i) (h.strain_decay i),
     fun i => scalarSmoothOfJoins W.chart (W.vorticityWeight i) W.centralRadius h.chart_valid
      (h.vorticity_joined i) (h.vorticity_core i) (h.vorticity_decay i)⟩

/-- info: 'AlpogeBuckmaster.Translation.InstanceData.Reduction.Native.coverReplay_of_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coverReplay_of_pinned

end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
