import Translation.AdjointDefectNativePrefix
import Translation.AdjointDefectCentreLinkedData
import Translation.AdjointDefectEnergyView
import Translation.AdjointDefectSecantView
import Translation.AdjointDefectTangent
import Certificate.AdjointDefectFreeProfiles

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown AdjointDefectEnclosure
open private linkedBase linkedAdjoint dataView from Translation.AdjointDefectCentreLinkedData
noncomputable section

/-- Centre secants on the full native candidate read the linked potential and
field series, while the exterior cap and radial envelope remain in the parent. -/
def nativeCentreSecant (s : Reduction.Layout n width c e m) (a : Sources s P)
    (j : Fin (parameters s)) : TensorMap (ParameterSecantQuery P (parameters s)) [Vec 3] :=
  secantOnView (linkedPrefix s a) (linkedCentreSecant s.base.base j)

abbrev NativePoint (P : TensorTy) (k : ℕ) := [P,Vec k,R0,Vec 3]

/-- The fixed adjoint and the moved velocity tangent share the exact linked
field table, but only the velocity tangent uses the parameter displacement. -/
def nativeAdjointValue (s : Reduction.Layout n width c e m) (a : Sources s P) (j : Fin (parameters s)) :
    TensorMap (NativePoint P (parameters s)) [Vec 3] :=
  let ls := s.base.base
  let adj := (dataView (linkedAdjoint ls)).pipeMaps (adjointValue (OffsetEnclosure.adjointLayout ls.base) j)
  (energySampleView (linkedPrefix s a) (parameters s)).pipeMaps adj

def nativeTangentValue (s : Reduction.Layout n width c e m) (a : Sources s P) (i : Fin (parameters s)) :
    TensorMap (NativePoint P (parameters s)) [Vec 3] :=
  let ls := s.base.base
  let tc := OffsetEnclosure.shiftLayout ls.base
  let family := dataView ((linkedBase ls).pipeMaps (OffsetEnclosure.familyInput ls.base))
  let value := family.pipeMaps (movedTangentValue tc.chart tc.centre tc.tangents (i.cast tc.arity.symm))
  (energySampleView (linkedPrefix s a) (parameters s)).pipeMaps value

def nativeFreeSecant (s : Reduction.Layout n width c e m) (a : Sources s P) (j i : Fin (parameters s)) :
    TensorMap (ParameterSecantQuery P (parameters s)) [Vec 3] :=
  freeProfileSecants (nativeTangentValue s a i) (nativeAdjointValue s a j)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
