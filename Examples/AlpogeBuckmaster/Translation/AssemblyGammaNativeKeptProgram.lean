import Translation.AssemblyGammaNativeLowBasisMap
import Translation.AssemblyGammaNativeSourceProgram
import Translation.AssemblyGammaNativeModeTables
import Translation.AssemblyGammaNativeResiduals
import Translation.CellLeafBasisCandidate

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyElimination Matrix
open AssemblyRows (rowRealMap rowMulMap rowComplexAt)
open CellReductionCredit (constant scalarAt)
open CellReductionPivot (binary entry)
open CellCalculusRecord.FiniteLayout (basisDegree)
open private endpoints_at from Translation.AssemblyGammaNativeProgram
open private fields from Translation.AssemblyCellBlockPack
open private start staticTable from Translation.AssemblyEliminationScalarProgram
open private gammaCharge from Translation.AssemblyGammaMatrices
noncomputable section
set_option maxRecDepth 2600
set_option maxHeartbeats 1000000
set_option hygiene false
set_option quotPrecheck false

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

def weightedProfiles (l : FiniteLayout P shift k) (K : Fin n) (ι : l.pairLabels) :
    Values P (PolyColumns 9 (l.rowCount K) l.pairDegree) :=
  NativeTensor.tabulate fun o =>
    match nativeWeightSlot l K (o 1) with
    | none => rowRealMap (constant 0)
    | some g =>
      rowMulMap (rowRealMap (constant (weightValue g))) (NativeTensor.entry (pairColumnMap l K ι)
        (PlaneJoins.coeffCoord (o 0) (finSumFinEquiv g) (o 2) (o 3)))

def nativeKeptCross (l : FiniteLayout P shift k) (K : Fin n) (ι : l.pairLabels)
    (radial height : Values P (EnergyLeaf.BasisCoefficients (basisDegree shift K))) :
    Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  (((lowBasisMap l K ι.val radial height).pairMaps (weightedProfiles l K ι)).pairMaps
    (l.toLayout.endpoints K)).pipeMaps (crossGram 9 (l.rowCount K) _ _ true)

def nativeGammaCharge {p : CellPlan n} (l : FiniteLayout P shift k) (v : p.Inputs P l.rowCount k)
    (K : Fin n) (ι : p.modes K) : Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  let w := binary .mul (constant 4) (nativeWeight v K ι)
  NativeTensor.tabulate fun o =>
    match nativeWeightSlot l K (o 0), nativeWeightSlot l K (o 1) with
    | some g, some h =>
      let scale := binary .div (constant (weightValue g * weightValue h)) w
      rowMulMap (rowRealMap scale) (NativeTensor.entry (nativeGram v K ι)
        (pairCoord (finSumFinEquiv g) (finSumFinEquiv h)))
    | _, _ => rowRealMap (constant 0)

def nativeKeptMatrix {p : CellPlan n} (l : FiniteLayout P shift k) (v : p.Inputs P l.rowCount k)
    (K : Fin n) (radial height : Values P (EnergyLeaf.BasisCoefficients (basisDegree shift K))) :
    Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  let kept := NativeTensor.sum (((shift.mesh.cells K).resolved.attach.toList).map fun ι =>
    if h : ι.val ∈ l.pairLabels then nativeKeptCross l K ⟨ι.val,h⟩ radial height else NativeTensor.zero)
  let charge := NativeTensor.sum ((gammaActiveLabels v K).attach.toList.map fun ι =>
    nativeGammaCharge l v K
      ⟨ι.val, (Finset.mem_filter.mp (show ι.val ∈ gammaActiveLabels v K from ι.property)).1⟩)
  (kept.pairMaps charge).pipeMaps (NativeTensor.combine true)

def nativeKeptRemainder {p : CellPlan n} (l : FiniteLayout P shift k) (v : p.Inputs P l.rowCount k)
    (K : Fin n) (radial height : Values P (EnergyLeaf.BasisCoefficients (basisDegree shift K))) :
    Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  let field := TreeCandidate.Packed.complexMatrix (TreeCandidate.Packed.fieldOffset
    (start p l.rowCount K) (fields (p.cell l.rowCount K)) 1)
  ((nativeKeptMatrix l v K radial height).pairMaps (v.blocks.pipeMaps field)).pipeMaps (NativeTensor.combine true)

end
end AlpogeBuckmaster.Translation.AssemblyGamma
