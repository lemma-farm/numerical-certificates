import Certificate.InstanceDataReductionSecants
import Certificate.ReferenceSecantEnvelope
import Certificate.WeightEnclosureReduction

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative

open NumericalCertificates RealNode ComplexNode FourierReference InstanceData
open private dataMap pull from Certificate.AppendBlock
open private inputRefs liftRefs from NumericalCertificates.DSL

/-- The step radius is the reciprocal of one plus the declared denominator.
Each residual has its own constant quadratic remainder allowance. -/
structure SecantLayout where
  radiusDenominator : ℕ
  gradientCurvature : Label → ℕ
  modalCurlCurvature : Label → ℕ
  physicalCurlCurvature : ℕ

abbrev SecantTests := [R0,R0,Vec 3,R0]

private def secantPremise (k : SecantLayout) : Region P SecantTests :=
  ⟨[[],[],[]], tensorMap [_w,ε,_σ,_y,h] =>
    letTensor room : R0 := ∑ᵀ over [h] => 1 / (1 + Expr.toReal (.integer (Int.ofNat k.radiusDenominator))) - h;
    yieldTensors [ε,h,room]⟩

private def secantQuery (s : Reduction.Layout n width c e m) (curvature : ℕ) :
    TensorMap (Reduction.Data s :: SecantTests) [Reduction.Data s,R0,Vec 3,R0,R0,R0] :=
  tensorMap [w,ε,σ,y,h] =>
    letTensor K : R0 := ∑ᵀ over [] => Expr.toReal (.integer curvature);
    yieldTensors [w,σ,y,h,K,ε]

private def secantWeights (s : Reduction.Layout n width c e m) :
    TensorMap (Reduction.Data s :: SecantTests) [CVec width] :=
  dataMap (weightInput s) SecantTests

private def gradientRow (s : Reduction.Layout n width c e m) (k : SecantLayout) (b : HarmonicLayout width) :
    Region (Reduction.Data s) SecantTests :=
  secantEnvelopeCheck (Reduction.modalGradientIncrements s b.label) s.weights.weights.length b.gradient
    (secantQuery s (k.gradientCurvature b.label)) (secantWeights s)

private def modalCurlRow (s : Reduction.Layout n width c e m) (k : SecantLayout) (b : HarmonicLayout width) :
    Region (Reduction.Data s) SecantTests :=
  secantEnvelopeCheck (Reduction.modalCurlIncrements s b.label) s.weights.weights.length b.vorticity
    (secantQuery s (k.modalCurlCurvature b.label)) (secantWeights s)

private def physicalCurlRow (s : Reduction.Layout n width c e m) (k : SecantLayout) :
    Region (Reduction.Data s) SecantTests :=
  secantEnvelopeCheck (Reduction.physicalCurlIncrements s) s.weights.weights.length s.weights.bounds.supVorticity
    (secantQuery s k.physicalCurlCurvature) (secantWeights s)

private def modalRows (s : Reduction.Layout n width c e m) (k : SecantLayout) (β : Label) :
    List (Region (Reduction.Data s) SecantTests) :=
  match s.weights.bounds.harmonics.find? (fun b => b.label == β) with
  | some b => [gradientRow s k b, modalCurlRow s k b]
  | none => []

private def secantRows (s : Reduction.Layout n width c e m) (k : SecantLayout) :
    List (Region (Reduction.Data s) SecantTests) :=
  physicalCurlRow s k :: (s.weights.bounds.harmonics.map HarmonicLayout.label).dedup.flatMap (modalRows s k)

/-- These extra tests use the existing reference and weight tensor. -/
def secantCertificate (s : Reduction.Layout n width c e m) (k : SecantLayout) :
    Certificate (Reduction.Data s) SecantTests :=
  ⟨secantPremise k, (secantRows s k).foldr Region.inter ⟨[],.ret .nil⟩⟩

abbrev WithSecantTests (s : Reduction.Layout n width c e m) := Tests s ++ SecantTests

private def headSlots (S : List TensorTy) : (T : List TensorTy) → Tuple (Slot (T ++ S)) T
  | [] => .nil
  | t :: ts => .cons .here (liftRefs t (headSlots S ts))

private def tailSlots (S : List TensorTy) : (T : List TensorTy) → Tuple (Slot (T ++ S)) S
  | [] => inputRefs S
  | t :: ts => liftRefs t (tailSlots S ts)

private def enclosureHead (s : Reduction.Layout n width c e m) :
    TensorMap (Reduction.Data s :: WithSecantTests s) (Reduction.Data s :: Tests s) :=
  .ret (.cons .here (liftRefs _ (headSlots SecantTests (Tests s))))

private def secantTail (s : Reduction.Layout n width c e m) :
    TensorMap (Reduction.Data s :: WithSecantTests s) (Reduction.Data s :: SecantTests) :=
  .ret (.cons .here (liftRefs _ (tailSlots SecantTests (Tests s))))

/-- The enclosure and secant tests share one candidate and retain both query sets. -/
def withSecantCertificate (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label) (k : SecantLayout) :
    Certificate (Reduction.Data s) (WithSecantTests s) :=
  let enclosure := certificate s p reps
  let secants := secantCertificate s k
  ⟨(pull (enclosureHead s) enclosure.premise).inter (pull (secantTail s) secants.premise),
    (pull (enclosureHead s) enclosure.conclusion).inter (pull (secantTail s) secants.conclusion)⟩

end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
