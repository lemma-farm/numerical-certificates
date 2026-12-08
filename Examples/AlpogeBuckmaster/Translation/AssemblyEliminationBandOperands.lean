import Translation.AssemblyEliminationBandRows
import Translation.AssemblyEliminationBandEnergyProgram
import Translation.AssemblyEliminationDominanceProgram
import Translation.AssemblyGammaNativeTensor

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly Breakdown.CellCert.CellAnalysis
open private bandEntry bandEntry_eq mesh_band_cast realEntry evalScalar from Translation.AssemblyEliminationScalarProgram
open private wallsOf lowWall highWall mesh_box_cast from Translation.AssemblyEliminationCellPairProgram
open private toCoeff from Translation.AssemblyEliminationBandEnergyProgram
open private BandSource.read from Translation.AssemblyEliminationBandProjection
open private pad from Translation.AssemblyEliminationFields
open private pairingMatrix from Translation.AssemblyEliminationMatrices
open AssemblyRows (rowComplexAt rowRealMap rowMulMap rowAddMap rowFiniteSum rowBinaryMap_eval rowFiniteSum_eval rowRealMap_eval)
open AssemblyGamma.NativeTensor (entry entry_eval)
open CellReductionCredit (constant scalarAt scalarCoord constant_eval)
open CellReductionPivot (binary binary_eval Arithmetic)
open private onBand from Translation.AssemblyEliminationBandRows
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges CellPlan.axes CellPlan.cell

set_option maxHeartbeats 1500000

private def nativeBandPoly (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n) (ι : Label)
    (j : Fin 9) (u : Fin (vars K)) : Values P (PolyTensor (p.degree K)) :=
  p.bandSourceView v K .rowMap ι u (gradSlot j)

private def nativeSourcePoly (p : CellPlan n) (v : p.Inputs P vars k) (walls : TensorMap [P] BoxWalls)
    (order : ℕ) (K : Fin n) (ι : Label) (j : Fin 9) (u : Fin (vars K)) :
    Values P (PolyTensor (p.degree K+1)) :=
  sourcePolyView (p.bandSourceView v K .potential ι u) (p.bandSourceView v K .pairing ι u)
     (lowWall walls) (highWall walls) (labelAzimuth order ι) j

def CellPlan.bandErrorView (p : CellPlan n) (v : p.Inputs P vars k) (walls : TensorMap [P] BoxWalls)
    (order : ℕ) (K : Fin n) (ι : Label) (j : Fin 9) (u : Fin (vars K)) :
    Values P (PolyTensor (p.degree K+1)) :=
  errorPolyView (nativeSourcePoly p v walls order K ι j u) (nativeBandPoly p v K ι j u)
    (bandEntry p v K ι (gradSlot j))

def CellPlan.zeroErrorView (p : CellPlan n) (v : p.Inputs P vars k) (walls : TensorMap [P] BoxWalls)
    (K : Fin n) (range : Values P (CMat (vars K) r)) (order : ℕ) (ι : Label) (j : Fin 9)
    (u : Fin r) : Values P (PolyTensor (p.degree K+1)) :=
  let slack := realEntry p v K 14 0
  let g := rowRealMap (binary .sub (constant 1) (binary .div slack slack))
  matrixEntries fun a b =>
    rowMulMap g (rowFiniteSum ((List.finRange (vars K)).map fun x =>
      rowMulMap (entry range (pairCoord x u))
        (entry (p.bandErrorView v walls order K ι j x) (pairCoord a b))))

/-- Form the full signed band sum with the computed coefficient error, using
ordinary real arithmetic for the slack and weight factors. -/
def CellPlan.bandEnergyView (p : CellPlan n) (v : p.Inputs P vars k) (walls : TensorMap [P] BoxWalls)
    (labels : Finset Label) (order : ℕ) (K : Fin n) : Values P (CMat (vars K) (vars K)) :=
  let slack := realEntry p v K 14 0
  onBand labels fun ι j =>
    let weight := bandEntry p v K ι (gradSlot j)
    let errorFactor := binary .div (constant (-1)) (binary .mul weight slack)
    let M := nativeBandPoly p v K ι j
    let S := nativeSourcePoly p v walls order K ι j
    let E := p.bandErrorView v walls order K ι j
    matrixEntries fun i h =>
      rowAddMap (rowMulMap (rowRealMap weight) (pairOnCell (M h) (M i) walls))
        (rowAddMap (rowMulMap (rowRealMap (constant (-2))) (pairOnCell (S h) (M i) walls))
          (rowMulMap (rowRealMap errorFactor) (pairOnCell (E h) (E i) walls)))

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
