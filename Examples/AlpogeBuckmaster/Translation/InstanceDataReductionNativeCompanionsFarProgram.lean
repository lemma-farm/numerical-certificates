import Certificate.InstanceDataWeightMirror
import Translation.InstanceDataReductionNativeCompanionsChargeProgram
import Certificate.InstanceDataReductionSecants
import Certificate.ReferenceFarField

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode ComplexNode
noncomputable section

/-- An exterior layout using the reference evaluators. Its packed reference
coordinates are checked against the reduction prefix by the certificate. -/
structure FarFieldView (s : Reduction.Layout n width c e m) (a : Sources s P) where
  reference : TensorMap [CVec a.exteriorWidth] [ReferenceInstantiation.Data s.base.base.base]
  bounds : FarField.ReferenceBounds a.exteriorWidth c e m
  layout_eq : a.exterior = FarField.onReference s.base.base.base reference bounds

def FarFieldView.alignment (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : FarFieldView s a) : Certificate P [R0] where
  premise := ⟨[[]], .ret (.cons (.next .here) .nil)⟩
  conclusion := InstanceDataWeightMirror.equalityCheck (a.exteriorData.pipeMaps v.reference)
    (a.reduction.pipeMaps (Reduction.secantReferenceInput s))

/-- The exterior tests and the reference comparison extend the same joined
reduction and cell charge checks. -/
def withFarFieldChecks (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : FarFieldView s a) :=
  CellReduction.join (CellReduction.identityView P) (CellReduction.identityView P)
    (withChargeChecks s a) (CellReduction.join a.exteriorData (CellReduction.identityView P)
      (FarField.certificate a.exterior) (v.alignment s a))

def beforeFarFieldChecks (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : FarFieldView s a) (w : (withFarFieldChecks s a v).witness) : (withChargeChecks s a).witness :=
  CellReduction.firstWitness _ _ _ _ w

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
