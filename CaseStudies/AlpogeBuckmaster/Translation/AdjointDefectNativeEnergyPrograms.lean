import Translation.AdjointDefectNativeViews
import Translation.AdjointDefectCentreLinkedData
import Translation.AdjointDefectEnergyView
import Translation.AdjointDefectFluxEnergy
import Certificate.AdjointDefectPinError
import Certificate.AdjointDefectTime

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode AdjointDefectEnclosure
open private linkedBase linkedAdjoint from Translation.AdjointDefectCentreLinkedData
open private coefficientRow from Translation.AdjointDefectNativeViews
open private forgetParameter from Translation.AdjointDefectPotential
open private fluxQuery from Translation.AdjointDefectFluxEnergy

noncomputable section

private abbrev NativeQuery (P : TensorTy) (k : ℕ) := [P,Vec k,R0,Vec 3]

private def onDefectView (view : TensorMap [P] [Q]) (f : TensorMap (NativeQuery Q k) ts) :
    TensorMap (NativeQuery P k) ts :=
  (energySampleView view k).pipeMaps f

abbrev nativePotentialLayout (s : Reduction.Layout n width c e m) := LinkedPotentials.potentialLayout s.base.base

private def linkedPinCoefficients (s : LinkedPotentials.Layout n) (j : Fin (LinkedPotentials.parameters s)) :
    TensorMap [LinkedPotentials.Data s] [Vec (LinkedPotentials.parameters s)] :=
  let b := s.base
  ((linkedBase s).pipeMaps (AppendBlock.suffixMap (ReductionCandidate.width b)
    (ReductionCandidate.linksWidth b))).pipeMaps (coefficientRow _ j)

def nativeThetaLayout (s : Reduction.Layout n width c e m) (a : Sources s P)
    (j : Fin (parameters s)) (layout : EnergyLayout P shells (parameters s)) : EnergyLayout P shells (parameters s) :=
  let f := (forgetParameter (LinkedPotentials.Data s.base.base) (parameters s)).pipeMaps
    (thetaField (nativePotentialLayout s) j)
  {layout with sample := onDefectView (linkedPrefix s a) f}

def nativeFluxLayout (s : Reduction.Layout n width c e m) (a : Sources s P)
    (j : Fin (parameters s)) (layout : EnergyLayout P shells (parameters s)) : EnergyLayout P shells (parameters s) :=
  layout.withDensity ((onDefectView (linkedPrefix s a) (fluxQuery (nativePotentialLayout s) j)).pipeMaps matrixDensity)

def nativePinErrorLayout (s : Reduction.Layout n width c e m) (a : Sources s P)
    (j : Fin (parameters s)) (layout : EnergyLayout P shells (parameters s)) : EnergyLayout P shells (parameters s) :=
  let f := (forgetParameter (LinkedPotentials.Data s.base.base) (parameters s)).pipeMaps
    (pinErrorField (nativePotentialLayout s) (linkedPinCoefficients s.base.base j) ProfileKey.azimuthOrder)
  {layout with sample := onDefectView (linkedPrefix s a) f}

private def linkedTimeDensity (s : LinkedPotentials.Layout n) (j : Fin (LinkedPotentials.parameters s)) :
    TensorMap (NativeQuery (LinkedPotentials.Data s) (LinkedPotentials.parameters s)) [R0] :=
  onDefectView (linkedAdjoint s) (adjointTimeDensity (OffsetEnclosure.adjointLayout s.base) j)

def nativeTimeLayout (s : Reduction.Layout n width c e m) (a : Sources s P)
    (j : Fin (parameters s)) (layout : EnergyLayout P shells (parameters s)) : EnergyLayout P shells (parameters s) :=
  layout.withDensity (onDefectView (linkedPrefix s a) (linkedTimeDensity s.base.base j))

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
