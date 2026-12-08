import Certificate.PairSurrogateNative
import Certificate.EnergyLeafLowSlots

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode ComplexNode
open private physicalMoment from Certificate.EnergyLeafLowSlots

/-- Exact squared envelope moment with the cylindrical radial factor. -/
def envelopeIntegral (e : ℕ) : TensorMap [PolynomialCoefficients 1 e,R0,R0,R0,R0] [R0] :=
  tensorMap [coeff,rlo,rhi,zlo,zhi] =>
    letTensor value : R0 := ∑ᵀ over [coeff[i,a,b] as c,coeff[j,f,g] as d,rlo,rhi,zlo,zhi] =>
      (c.re*d.re+c.im*d.im) * (physicalMoment rlo rhi (a+f+1) * physicalMoment zlo zhi (b+g));
    yieldTensors [value]

def divideCost : TensorMap [R0,R0] [R0] :=
  tensorMap [v,t] =>
    letTensor out : R0 := ∑ᵀ over [v,t] => v/(4*t);
    yieldTensors [out]

private def add : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor out : R0 := ∑ᵀ over [a,b] => a+b;
    yieldTensors [out]

def total (xs : List (TensorMap Γ [R0])) : TensorMap Γ [R0] :=
  xs.foldr (fun x tail => (x.pairMaps tail).pipeMaps add)
    (.bind (t := R0) (∑ᵀ over [] => 0) (.ret (.cons .here .nil)))

/-- Certify a nonnegative margin by checking every positive rounding slack. -/
def weakMargin (x y : TensorMap [P] [R0]) : Region P Tests :=
  let margin : TensorMap [R0,R0,R0] [R0] := tensorMap [x,y,ε] =>
    letTensor value : R0 := ∑ᵀ over [x,y,ε] => x-y+ε;
    yieldTensors [value]
  ⟨[[]], ((((base P).pipeMaps x).pairMaps ((base P).pipeMaps y)).pairMaps
    (roundoff P)).pipeMaps margin⟩

def positiveScalar (x : TensorMap [P] [R0]) : Region P Tests :=
  ⟨[[]], (base P).pipeMaps x⟩

end AlpogeBuckmaster.Translation.PairSurrogate.Native
