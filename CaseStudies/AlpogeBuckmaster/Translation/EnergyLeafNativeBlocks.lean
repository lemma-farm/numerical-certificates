import Translation.EnergyLeafNativeMode

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode ComplexNode CellPolynomials Polynomial Matrix
open Breakdown.CertCell Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellEnergy Breakdown.CellCert.CellFormula
open CellCalculusRecord
open TensorMap (pipeMaps_eval)
open Classical
open private faceDatum from Translation.EnergyLeafNativeFaceReplay
open private nativeBases from Translation.EnergyLeafNativeOperands
noncomputable section

set_option synthInstance.maxHeartbeats 130000

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellCalculusLayout.layout CellCalculusLayout.modeLayout CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles CellCalculusRecord.Fields.toPaper
  CellCalculusRecord.Layout.layouts CellCalculusLayout.modeLayouts CellLayout.Datum

variable {n k : ℕ} {s : RowShift.Layout n} {P : TensorTy} {C : Type}

private def nativeModeForm (l : FiniteLayout P s k) (I : Fin n)
    (radial height : TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s I)])
    (w : Tensor P) (ι : (s.mesh.cells I).resolved) :
    Matrix (faceDatum s I ι.val) (faceDatum s I ι.val) ℂ :=
  let L := (l.toLayout.layouts w I).layout ι.val
  let B := (nativeBases radial height w).decode
  let t := CellLeaf.decode l.leaf w I
  let field := project (l.leafField I ι).coefficients w
  fun d e =>
    ((finiteComponentMoments L.box (BasisPolynomials.ofBases B L.degCoef L.degSide)).energyForm
      (layoutIndex L) s.rows.azimuthOrder (fun _ => t.hessFloor ι.val)
        (fun _ => t.curlHessFloor ι.val) (fun _ => 0)) d e
    + finiteLowSlotFormWithBases L field
        (slotBasisTable L.degCoef B.radialCoef) (slotBasisTable L.degCoef B.heightCoef) d e

private def packModeBlocks (l : FiniteLayout P s k) (I : Fin n)
    (F : ∀ ι : (s.mesh.cells I).resolved, Matrix (faceDatum s I ι.val) (faceDatum s I ι.val) ℂ) :
    Matrix (Native s l.ports k I) (Native s l.ports k I) ℂ :=
  Matrix.fromBlocks (Matrix.fromBlocks (Matrix.blockDiagonal' F) 0 0 0) 0 0 0

private def nativeEnergyBlocks (l : FiniteLayout P s k) (I : Fin n)
    (radial height : TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s I)])
    (w : Tensor P) : Matrix (Native s l.ports k I) (Native s l.ports k I) ℂ :=
  packModeBlocks l I (nativeModeForm l I radial height w)

/-- The native energy entry installs one diagonal block per resolved mode
and leaves the port and pin blocks zero. -/
private theorem nativeEntry_blocks (l : FiniteLayout P s k) (I : Fin n)
    (radial height : TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s I)])
    (w : Tensor P)
    (hBox : IsCellBox ((l.toLayout.mesh w).box I))
    (hBasis : (nativeBases radial height w).Matches (l.toLayout.layouts w I).bases)
    (hSide : ∀ ι : (s.mesh.cells I).resolved,
      (NativeMode s I ι.val).degSide + 1 ≤ (NativeMode s I ι.val).degCoef)
    (a b : Native s l.ports k I) :
    readComplex (nativeEntry l I radial height a b) w =
      nativeEnergyBlocks l I radial height w a b := by
  unfold nativeEnergyBlocks packModeBlocks
  rcases a with (⟨α,d⟩ | a) | a <;> rcases b with (⟨β,e⟩ | b) | b
  all_goals
    try
      simp only [nativeEntry, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, complexLiteral_eval,
        Int.cast_zero]
      rfl
  simp only [nativeEntry, Matrix.fromBlocks_apply₁₁]
  by_cases equal : β = α
  · subst β
    rw [dite_eq_left rfl, Matrix.blockDiagonal'_apply_eq]
    exact nativeModeEntry_eval l I α radial height w hBox hBasis (hSide α) d e
  · rw [dite_eq_right equal, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm equal)]
    simp only [complexLiteral_eval, Int.cast_zero]
    rfl

private theorem nativeEnergyFormMap_blocks (l : FiniteLayout P s k) (I : Fin n)
    (radial height : TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s I)])
    (w : Tensor P) (hBox : IsCellBox ((l.toLayout.mesh w).box I))
    (hBasis : (nativeBases radial height w).Matches (l.toLayout.layouts w I).bases)
    (hSide : ∀ ι : (s.mesh.cells I).resolved,
      (NativeMode s I ι.val).degSide + 1 ≤ (NativeMode s I ι.val).degCoef)
    (i j : Fin (l.rowCount I)) :
    project (nativeEnergyFormMap l I radial height) w (pairCoord i j) =
      nativeEnergyBlocks l I radial height w ((l.cellRow I).symm i) ((l.cellRow I).symm j) := by
  have readEntry := AssemblyElimination.matrixEntries_at
    (fun u v => nativeEntry l I radial height ((l.cellRow I).symm u) ((l.cellRow I).symm v)) w i j
  exact readEntry.trans
    (nativeEntry_blocks l I radial height w hBox hBasis hSide ((l.cellRow I).symm i) ((l.cellRow I).symm j))

end
end AlpogeBuckmaster.Translation.EnergyLeaf
