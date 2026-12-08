import Certificate.AssemblyPotentialNativeMomentMatrix
import Certificate.AssemblyGammaNativeTail
import Certificate.AssemblyGammaNativeResiduals
import Certificate.AssemblyElimination
import Translation.AssemblyGammaNativeTensor

namespace AlpogeBuckmaster.Translation.AssemblyPotential

open NumericalCertificates RealNode ComplexNode
open AssemblyGamma AssemblyElimination
open TreeCandidate.Program (Values)
open AssemblyRows (rowRealMap rowMulMap)
open CellReductionCredit (ScalarMap)
noncomputable section

/-- The raw kept moments are obtained from the exact coefficient projection
and the same cell walls as the normal equations. -/
def keptMomentMap (data : TensorMap [P] [PolyColumns n n d]) (walls : TensorMap [P] Walls) :
    TensorMap [P] [CMat n n] :=
  (data.pairMaps walls).pipeMaps (momentMatrixProgram n d)

private def singleComponent (a : Values P (PortColumns n d)) : Values P (PolyColumns 1 n d) :=
  NativeTensor.tabulate fun o => NativeTensor.entry a (Fin.cases (o 1) (pairCoord (o 2) (o 3)))

/-- This subtracts the projection from the weighted port polynomial before
contracting its line-weight Gram over the original rectangle. -/
def portGramMap (field : Values P (PortColumns n d)) (projection : Values P (PortColumns n e))
    (walls : TensorMap [P] Walls) (axis : Bool) : Values P (CMat n n) :=
  let tail := ((singleComponent field).pairMaps (singleComponent projection)).pipeMaps
    (tailColumns 1 n d e (!axis))
  ((tail.pairMaps tail).pairMaps walls).pipeMaps (crossGram 1 n (max (d+1) e) (max (d+1) e) axis)

private def scaleMatrix (a : ScalarMap P) (M : Values P (CMat n n)) :
    Values P (CMat n n) :=
  NativeTensor.tabulate fun o => rowMulMap (rowRealMap a) (NativeTensor.entry M o)

private def combineMatrix (sub : Bool) (a b : Values P (CMat n n)) :
    Values P (CMat n n) :=
  (a.pairMaps b).pipeMaps (NativeTensor.combine sub)

private def sumMatrices {I : Type} [Fintype I] (f : I → Values P (CMat n n)) :
    Values P (CMat n n) :=
  NativeTensor.sum (Finset.univ.toList.map f)

/-- Restrict the residual read by the potential certificate to the exact
finite column coordinates. The resulting matrix has real entries. -/
def restrictedGram (rows width : ℕ) (range : TensorMap [P] [CMat rows width])
    (residual : TensorMap [P] [CMat rows rows]) : TensorMap [P] [CMat width width] :=
  (range.pairMaps residual).pipeMaps (keptRestriction rows width)

private def gramArgs (data : TensorMap [P] [CMat width width]) :
    TensorMap [P,R0,CVec width] [CMat width width,R0,CVec width] :=
  let parent : TensorMap [P,R0,CVec width] [P] := .ret (.cons .here .nil)
  let query : TensorMap [P,R0,CVec width] [R0,CVec width] := .ret (.cons (.next .here) (.cons (.next (.next .here)) .nil))
  (parent.pipeMaps data).pairMaps query

/-- Apply the existing weak matrix test after the two computed parent
projections have been restricted to the native row range. -/
def restrictedGramCertificate (rows width : ℕ) (range : TensorMap [P] [CMat rows width])
    (residual : TensorMap [P] [CMat rows rows]) : Certificate P [R0,CVec width] :=
  let args := gramArgs (restrictedGram rows width range residual)
  let raw := weakForm width
  ⟨⟨raw.premise.shapes,args.pipeMaps raw.premise.residuals⟩,
    ⟨raw.conclusion.shapes,args.pipeMaps raw.conclusion.residuals⟩⟩

end
end AlpogeBuckmaster.Translation.AssemblyPotential
