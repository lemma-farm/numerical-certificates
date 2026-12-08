import Certificate.AssemblyRowFunctionalNativeActuatorProgram
import Certificate.PairSurrogateNativeBudget

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
open NumericalCertificates RealNode ComplexNode CellPolynomials

def envelopeColumn (d : ℕ) : TensorMap [CMat (d+1) (d+1)] [⟨.complex,[1,3,d+1,d+1]⟩] :=
  tensorMap [coef] =>
    letTensor out : ⟨.complex,[1,3,d+1,d+1]⟩ := ∑ᵀ (t,c,r,z) over [coef[r,z]] => δ[c,0]*coef;
    yieldTensors [out]

def envelopeCost (walls : TensorMap [P] [Vec 4]) (coef : TensorMap [P] [CMat (d+1) (d+1)]) :
    TensorMap [P] [R0] :=
  (((coef.pipeMaps (envelopeColumn d)).pairMaps (walls.pipeMaps endpoints)).pipeMaps
    (testBlockMatrix 1 d d)).pipeMaps
      (tensorMap [a] =>
        letTensor out : R0 := ∑ᵀ over [a[i,j]] => a.re;
        yieldTensors [out])

def actuatorBudgetCheck (cap : TensorMap [P] [R0]) (moments : List (TensorMap [P] [R0])) : Region P Tests :=
  let x := (base P).pipeMaps cap
  let y := (base P).pipeMaps (PairSurrogate.Native.total moments)
  ⟨[[]], ((x.pairMaps y).pairMaps (slack P)).pipeMaps
    (tensorMap [cap,cost,ε] =>
      letTensor out : R0 := ∑ᵀ over [cap,cost,ε] => cap-cost+ε;
      yieldTensors [out])⟩

end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
