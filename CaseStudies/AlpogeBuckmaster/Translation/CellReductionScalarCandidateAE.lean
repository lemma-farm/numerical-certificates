import Translation.InstanceDataReductionNativeOffsetSound

namespace AlpogeBuckmaster.Translation.ReductionOffset
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation MeasureTheory
open private OffsetInstalled LayerFields EntryFields from Translation.InstanceDataReductionNativeOffsetSound
noncomputable section

attribute [local irreducible] OffsetEnclosure.candidate withFields OffsetEnclosure.extensionData OffsetEnclosure.baseData
  OffsetEnclosure.profile OffsetEnclosure.withPackedOffset OffsetEnclosure.linkedOffset
  OffsetEnclosure.defectAt OffsetEnclosure.defectProgram OffsetEnclosure.coefficientProgram
  InstantiationCandidate.decodePressure

set_option maxHeartbeats 500000 in
theorem defect_ae_from_candidate
    (s : ReductionAdjoint.Layout n) (shells : ℕ) (checked : (ReductionOffset.checkedPrograms s shells).witness)
    (d : CellLayerData (ReductionAdjoint.parameters s) C e m) (B : ReductionEntries (ReductionAdjoint.parameters s))
    (agree : OffsetEnclosure.Agrees) (symmetries : OffsetEnclosure.ProfileSymmetries)
    (inst : InstantiationBounded d B.profile B.pressure B.adjointFields)
    (installed : OffsetInstalled d B) (q : Fin (ReductionAdjoint.parameters s) → ℝ) (t : ℝ) :
    let c₀ := s.base.base
    let packed := OffsetEnclosure.extensionData c₀ shells (ReductionOffset.reductionView s) checked.val
    let b := OffsetEnclosure.baseData c₀ shells packed
    ∀ (linked : Tensor (ReductionCandidate.Data c₀)), b = linked →
    LayerFields c₀ d b → EntryFields c₀ shells packed B →
    ∀ᵐ y : Space ∂volume,
      OffsetEnclosure.defectAt c₀ linked (OffsetEnclosure.defectProgram c₀) q t y = d.cert.defect q t y := by
  intro c₀ packed b linked samePrefix layer entries
  subst linked
  obtain ⟨_, _, _, act⟩ := layer
  obtain ⟨profile, pressure, _, offsetEntry⟩ := entries
  have cert : Offset.withOffsetData d.cert B.offset = d.cert :=
    congrArg (fun D : CellLayerData (ReductionAdjoint.parameters s) C e m => D.cert)
      (show {d with cert := Offset.withOffsetData d.cert B.offset} = d from installed)
  have vel : d.cert.profile = (OffsetEnclosure.profile c₀ b).field := by
    rw [profile]
    exact funext inst.1.profile_eq
  have hess : d.cert.profileSecondDeriv = (OffsetEnclosure.profile c₀ b).secondDeriv := by
    rw [profile]
    exact funext inst.1.profileSecondDeriv_eq
  let coeff := OffsetEnclosure.coefficientProgram c₀
  let defect := OffsetEnclosure.defectProgram c₀
  let pairs := ReductionOffset.pairWitness s shells coeff defect checked
  let field := OffsetEnclosure.withoutPairs c₀ shells coeff pairs
  have sameData : OffsetEnclosure.baseData c₀ shells field.val = b :=
    congrArg (OffsetEnclosure.baseData c₀ shells)
      (ReductionOffset.pairWitness_data s shells coeff defect checked)
  have ae := OffsetEnclosure.defectProgram_ae c₀ shells field d.cert
    (OffsetEnclosure.withPackedOffset c₀ shells packed B.offset) agree symmetries
    (by rwa [sameData]) (by rwa [sameData]) (by rwa [sameData]) q t
  dsimp only at ae
  rw [sameData] at ae
  have grad : ∀ y, d.cert.pressureGrad q t y =
      gradient (fun z => (InstantiationCandidate.decodePressure c₀ (ReductionCandidate.core c₀ b)).pressure
        (OffsetEnclosure.profile c₀ b) q t z - ‖d.cert.profile q t z‖ ^ 2 / 2) y := by
    rw [pressure, profile]
    exact inst.2.1.pressureGrad_eq q t
  have h := ae grad
  rwa [offsetEntry, cert] at h

end
end AlpogeBuckmaster.Translation.ReductionOffset
