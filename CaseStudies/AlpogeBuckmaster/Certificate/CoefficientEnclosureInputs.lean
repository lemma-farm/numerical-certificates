import Certificate.CoefficientEnclosure
import Certificate.ModeCoverLabels

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ModeCoverLabels

abbrev EpsInteraction := List.replicate 10 R0
abbrev MuInteraction := List.replicate 6 R0

/-- Attach the exact frequency to the frame of a specified harmonic. -/
def frequencyMagnitude (ξ : Label) : TensorMap [R0,R0] [R0] :=
  tensorMap [period,frame] =>
    letTensor freq : R0 := ModeCoverLabels.frequency period frame ξ;
    letTensor magnitude : R0 := ∑ᵀ over [freq] => |freq|;
    yieldTensors [magnitude]

def epsWithFrequency : TensorMap (List.replicate 10 R0) EpsInteraction :=
  tensorMap [mem,in₀,in₁,in₂,in₃,out₀,out₁,out₂,out₃,freq] =>
    yieldTensors [mem,freq,in₀,in₁,in₂,in₃,out₀,out₁,out₂,out₃]

def muWithFrequency : TensorMap (List.replicate 6 R0) MuInteraction :=
  tensorMap [mem,in₀,in₁,out₀,out₁,freq] => yieldTensors [mem,freq,in₀,in₁,out₀,out₁]

def epsSetInteraction (member : Bool) : TensorMap (List.replicate 9 R0) EpsInteraction :=
  tensorMap [freq,in₀,in₁,in₂,in₃,out₀,out₁,out₂,out₃] =>
    letTensor mem : R0 := ∑ᵀ over [] => if member then 1 else 0;
    yieldTensors [mem,freq,in₀,in₁,in₂,in₃,out₀,out₁,out₂,out₃]

def muSetInteraction (member : Bool) : TensorMap (List.replicate 4 R0) MuInteraction :=
  tensorMap [freq,in₀,out₀,out₁] =>
    letTensor mem : R0 := ∑ᵀ over [] => if member then 1 else 0;
    letTensor in₁ : R0 := ∑ᵀ over [] => 0;
    yieldTensors [mem,freq,in₀,in₁,out₀,out₁]

def epsPacket : TensorMap (List.replicate 11 R0 ++ [R0] ++ EpsInteraction ++ [R0,R0]) EpsArgs :=
  tensorMap [w,dw,s₁,s₂,len,t₀,t₁,t₂,t₃,scale,speed,frame,mem,freq,in₀,in₁,in₂,in₃,
      out₀,out₁,out₂,out₃,sV,sGV] =>
    yieldTensors [mem,w,dw,s₁,s₂,len,t₀,t₁,t₂,t₃,scale,speed,frame,freq,
      in₀,in₁,in₂,in₃,out₀,out₁,out₂,out₃,sV,sGV]

def muPacket : TensorMap (List.replicate 6 R0 ++ [R0] ++ MuInteraction ++ [R0,R0]) MuArgs :=
  tensorMap [w,dw,share,t₄,eta,speed,frame,mem,freq,in₀,in₁,out₀,out₁,cμ,hsum] =>
    yieldTensors [mem,w,dw,share,t₄,eta,speed,frame,freq,in₀,in₁,out₀,out₁,cμ,hsum]

def coefficientGlobalPacket : TensorMap (List.replicate 9 R0) (List.replicate 6 R0) :=
  tensorMap [d,z,dd,dz,c,_cμ,_sV,_sGV,wt] => yieldTensors [d,z,dd,dz,c,wt]

end AlpogeBuckmaster.Translation.CoefficientEnclosure
