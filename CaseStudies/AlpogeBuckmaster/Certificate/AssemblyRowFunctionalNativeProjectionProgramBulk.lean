import Certificate.AssemblyRowFunctionalNativeProjectionProgramAffine

namespace AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram

open NumericalCertificates AssemblyGamma
open ComplexNode (CMat)
open InstanceDataPins (Coefficients)

private def columnSquare (d : ℕ) : TensorMap [PolyColumns 1 1 d] [CMat (d+1) (d+1)] :=
  tensorMap [x] =>
    letTensor out : CMat (d+1) (d+1) := ∑ᵀ (i,j) over [x[r,c,i,j]] => x;
    yieldTensors [out]

abbrev bulkDegree (d e t : ℕ) := max (max (d+1) e + 1) t

/-- Compare the native bulk tail and the projected source in physical monomials. -/
def bulkMap {P : TensorTy} {d e t : ℕ}
    (source : TensorMap [P] [PolyColumns 1 1 d])
    (low : TensorMap [P] [PolyColumns 1 1 e])
    (bulk : TensorMap [P] [Coefficients t]) (walls : TensorMap [P] Walls) :
    TensorMap [P] [CMat (bulkDegree d e t + 1) (bulkDegree d e t + 1)] :=
  let tail := (source.pairMaps low).pipeMaps (tailColumns 1 1 d e false)
  let difference := (tail.pairMaps (referenceColumnMap bulk walls)).pipeMaps
    (tailColumns 1 1 (max (d+1) e) t false)
  difference.pipeMaps (columnSquare (bulkDegree d e t))

end AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram
