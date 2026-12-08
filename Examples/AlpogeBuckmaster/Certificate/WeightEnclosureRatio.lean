import Certificate.WeightEnclosureFrequency

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode

def activeMu (modes : Fin m → List Label) (i : Label) (j : Fin m) : Bool :=
  decide (i ∈ modes j ∨ -i ∈ modes j)

def muSupport (modes : Fin m → List Label) : List Label :=
  (List.finRange m).flatMap fun j => modes j ++ (modes j).map Neg.neg

def muMask (modes : Fin m → List Label) (i : Label) : Step Γ (Flags m) :=
  ∑ᵀ (j) over [] => ShiftEnclosure.flagEntry ((List.finRange m).filter (activeMu modes i)) j

def ratioSums (modes : Fin m → List Label) (i : Label) :
    TensorMap [Vec m,Vec m,R0,R0,R0] [R0,R0,R0,R0] :=
  tensorMap [weight,frame,P,ratio,ε] =>
    letTensor mask : Flags m := muMask modes i;
    letTensor mass : R0 := ∑ᵀ over [weight[j] as a,mask[j] as gate] => Expr.toReal gate*a;
    letTensor weightedFreq : R0 := ∑ᵀ over [weight[j] as a,frame[j] as f,mask[j] as gate,P] =>
      Expr.toReal gate * |2*Expr.pi*(Expr.toReal (.integer i.1))/P+f*(Expr.toReal (.integer i.2))| * a;
    yieldTensors [mass,weightedFreq,ratio,ε]

def ratioMargin : TensorMap [R0,R0,R0,R0] [R0] :=
  tensorMap [mass,frequency,ratio,ε] =>
    letTensor margin : R0 := ∑ᵀ over [mass,frequency,ratio,ε] => ratio*frequency-mass^2+ε;
    yieldTensors [margin]

def ratioSignRow (m : ℕ) : TensorMap [Vec m,Vec m,R0,R0,R0] [R0] :=
  tensorMap [_weight,_frame,_P,ratio,ε] =>
    letTensor margin : R0 := ∑ᵀ over [ratio,ε] => ratio+ε;
    yieldTensors [margin]

def ratioSign (m : ℕ) (args : TensorMap (P :: T) [Vec m,Vec m,R0,R0,R0]) : Region P T :=
  ⟨[[]],args.pipeMaps (ratioSignRow m)⟩

def ratioMode (modes : Fin m → List Label) (i : Label)
    (args : TensorMap (P :: T) [Vec m,Vec m,R0,R0,R0]) : Region P T :=
  ⟨[[]],args.pipeMaps ((ratioSums modes i).pipeMaps ratioMargin)⟩

/-- Only the finite signed supports can contribute. Always check the sign
of the ratio even when the list of mode pieces is empty. -/
def ratioChecks (modes : Fin m → List Label)
    (args : TensorMap (P :: T) [Vec m,Vec m,R0,R0,R0]) : Region P T :=
  ((muSupport modes).map fun i => ratioMode modes i args).foldr Region.inter (ratioSign m args)

end AlpogeBuckmaster.Translation.WeightEnclosure
