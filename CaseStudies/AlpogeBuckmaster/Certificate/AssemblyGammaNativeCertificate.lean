import Certificate.AssemblyElimination
import Certificate.TreeCandidateProgramTools
import Certificate.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyGamma.NativeCertificate
open NumericalCertificates RealNode ComplexNode

abbrev Tests (width : ℕ) := [R0, CVec width]
abbrev Values (P A : TensorTy) := TensorMap [P] [A]

def static (a : Values P A) : TensorMap (P :: Tests width) [A] :=
  (TensorMap.ret (.cons .here .nil)).pipeMaps a

def slack : TensorMap (P :: Tests width) [R0] :=
  .ret (.cons (.next .here) .nil)

def vectorPrefix (width n : ℕ) : TensorMap [CVec width] [CVec n] :=
  tensorMap [x] =>
    letTensor out : CVec n := ∑ᵀ (i) over [x[j] as z] => δ[i,j]*z;
    yieldTensors [out]

def testVector : TensorMap (P :: Tests width) [CVec n] :=
  (TensorMap.ret (.cons (.next (.next .here)) .nil)).pipeMaps (vectorPrefix width n)

def weakForm (a : Values P (CMat n n)) : Region P (Tests width) :=
  ⟨[[]], (((static a).pairMaps slack).pairMaps testVector).pipeMaps
    (AssemblyElimination.weakForm n).conclusion.residuals⟩

def weakTable (a : Values P (Vec n)) : Region P (Tests width) :=
  ⟨[[n]], ((static a).pairMaps slack).pipeMaps
    (AssemblyElimination.weakTable n).conclusion.residuals⟩

def positive (a : Values P (Vec n)) : Region P (Tests width) :=
  ⟨[[n]], static a⟩

def vanish (a : Values P (CMat nrows cols)) : Region P (Tests width) :=
  ⟨[[nrows,cols]], ((static a).pairMaps slack).pipeMaps (TreeGauge.zeroEntries nrows cols)⟩

def certificate (checks : List (Region P (Tests width))) : Certificate P (Tests width) where
  premise := ⟨[[]],slack⟩
  conclusion := checks.foldr Region.inter ⟨[],.ret .nil⟩

end AlpogeBuckmaster.Translation.AssemblyGamma.NativeCertificate
