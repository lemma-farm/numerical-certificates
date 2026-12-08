import Translation.EnergyLeafNativeDecodedBlocks
import Translation.EnergyLeafNativeValidity

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode ComplexNode CellPolynomials Polynomial Matrix
open Breakdown.CertCell Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellEnergy Breakdown.CellCert.CellFormula
open CellCalculusRecord
open TensorMap (pipeMaps_eval)
open Classical
open private meshAt from Translation.CellLeafBasisCandidate
open private nativeEnergyFormMap_blocks from Translation.EnergyLeafNativeBlocks
open private decodedEnergyBlocks from Translation.EnergyLeafNativeDecodedBlocks
open private nativeEnergyBasis_valid nativeEnergySide_valid from Translation.EnergyLeafNativeValidity

noncomputable section

set_option synthInstance.maxHeartbeats 130000

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellCalculusLayout.layout CellCalculusLayout.modeLayout CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles CellCalculusRecord.Fields.toPaper
  CellCalculusRecord.Layout.layouts CellCalculusLayout.modeLayouts CellLayout.Datum

variable {n k : ℕ} {s : RowShift.Layout n} {P : TensorTy} {C : Type}

set_option maxHeartbeats 150000 in
/-- The compiler reads the same basis and local matrix tables as the native
cell entry. Its matrix uses the exact signed-tree coordinate equivalence. -/
theorem nativeEnergyFormMap_eval (l : FiniteLayout P s k)
    (radial height : (I : Fin n) → TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s I)])
    (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) (hOrder : D.azimuthOrder = s.rows.azimuthOrder)
    (hBox : IsCellBox (D.mesh.box K))
    (hLayout : IsCellModeLayouts D.azimuthOrder D.mesh K ((l.decodeWithPins w D same).layouts K))
    (hBasis : (l.energyTables radial height w D same K).basis.Matches
      ((l.decodeWithPins w D same).layouts K).bases)
    (i j : Fin (l.rowCount (Fin.cast (congrArg CellMesh.count same).symm K))) :
    let R := l.decodeWithPins w D same
    let T := l.energyTables radial height w D same K
    let row := l.paperRow w D same K
    let I := Fin.cast (congrArg CellMesh.count same).symm K
    project (nativeEnergyFormMap l I (radial I) (height I)) w (pairCoord i j) =
      finiteEnergyLeafForm R K T.basis (T.mode R) (row.symm i) (row.symm j) := by
  let I := K.cast (congrArg CellMesh.count same).symm
  have geometry := meshAt same.symm K
  have box : IsCellBox ((l.toLayout.mesh w).box I) := geometry.1 ▸ hBox
  have basis := nativeEnergyBasis_valid l radial height w D same K hBasis
  have side := nativeEnergySide_valid l w D same K hLayout
  exact (nativeEnergyFormMap_blocks l I (radial I) (height I) w box basis side i j).trans
    (decodedEnergyBlocks l radial height w D same K hOrder i j)

end
end AlpogeBuckmaster.Translation.EnergyLeaf
