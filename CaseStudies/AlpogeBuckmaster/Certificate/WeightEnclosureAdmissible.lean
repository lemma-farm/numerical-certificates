import Certificate.WeightEnclosureBounds
import Certificate.WeightEnclosureFrequency
import Certificate.WeightEnclosureNorms
import Certificate.WeightEnclosureRatio
import Certificate.WeightEnclosureSpeed

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode

/-- Slack, parameter seed, time, point, test direction, and signed
mode. The parameter evaluator projects the seed before sampling. -/
abbrev EnclosureTests (k : ℕ) := [R0,Vec k,R0,Vec 3,Vec 3,Flags 2]

structure EnclosurePrograms (P : TensorTy) (k e m : ℕ) where
  ampW : Label → TensorMap (P :: EnclosureTests k) [CVec 3,R0,R0]
  ampGradW : Label → TensorMap (P :: EnclosureTests k) [CVec 9,R0,R0]
  ampVort : Label → TensorMap (P :: EnclosureTests k) [CVec 3,R0,R0]
  ampGradVort : Label → TensorMap (P :: EnclosureTests k) [CVec 9,R0,R0]
  supVort : TensorMap (P :: EnclosureTests k) [CVec 3,R0,R0]
  supGradVort : TensorMap (P :: EnclosureTests k) [CVec 3,R0,R0]
  epsSpeed : Fin e → TensorMap (P :: EnclosureTests k) [Vec 3,Vec 3,R0,R0,R0]
  muSpeed : Fin m → TensorMap (P :: EnclosureTests k) [Vec 3,Vec 3,R0,R0,R0]
  epsFrame : Fin e → TensorMap (P :: EnclosureTests k) [R0,R0]
  muFrame : Fin m → TensorMap (P :: EnclosureTests k) [R0,R0]
  muRatio : TensorMap (P :: EnclosureTests k) [Vec m,Vec m,R0,R0,R0]
  epsSum : TensorMap (P :: EnclosureTests k) [Vec e,R0,R0]
  epsGradSum : TensorMap (P :: EnclosureTests k) [Vec e,R0,R0]
  conv : TensorMap (P :: EnclosureTests k) [Vec 2,R0,R0]

def harmonicChecks (p : EnclosurePrograms P k e m) (i : Label) : List (Region P (EnclosureTests k)) :=
  [amplitudeCheck 3 (p.ampW i),amplitudeCheck 9 (p.ampGradW i),
   amplitudeCheck 3 (p.ampVort i),amplitudeCheck 9 (p.ampGradVort i)]

def epsChecks (s : Layout width c e m) (p : EnclosurePrograms P k e m) (i : Fin e) :
    List (Region P (EnclosureTests k)) :=
  [speedCheck (p.epsSpeed i),oneSidedCheck (p.epsFrame i) (s.eps i).modeList]

def muChecks (s : Layout width c e m) (p : EnclosurePrograms P k e m) (i : Fin m) :
    List (Region P (EnclosureTests k)) :=
  [speedCheck (p.muSpeed i),oneSidedCheck (p.muFrame i) (s.mu i).modeList]

def baseChecks (s : Layout width c e m) (p : EnclosurePrograms P k e m) : List (Region P (EnclosureTests k)) :=
  [amplitudeCheck 3 p.supVort,amplitudeCheck 3 p.supGradVort,
   ratioChecks (fun i => (s.mu i).modeList) p.muRatio,
   sumCheck e p.epsSum,sumCheck e p.epsGradSum,sumCheck 2 p.conv]

def enclosureChecks (s : Layout width c e m) (b : BoundLayout width e m) (p : EnclosurePrograms P k e m) :
    List (Region P (EnclosureTests k)) :=
  baseChecks s p ++ b.harmonics.flatMap (fun h => harmonicChecks p h.label) ++
    (List.finRange e).flatMap (epsChecks s p) ++ (List.finRange m).flatMap (muChecks s p)

/-- Every field and weight sample is evaluated from the same candidate and
query, then compared using the paper's norm, frequency, or sum residual. -/
def enclosureCertificate (s : Layout width c e m) (b : BoundLayout width e m)
    (p : EnclosurePrograms P k e m) : Certificate P (EnclosureTests k) where
  premise := ⟨[[]],tensorMap [_w,ε,_q,_σ,_x,_d,_i] => yieldTensors [ε]⟩
  conclusion := (enclosureChecks s b p).foldr Region.inter ⟨[],.ret .nil⟩

end AlpogeBuckmaster.Translation.WeightEnclosure
