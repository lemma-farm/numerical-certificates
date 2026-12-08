import Translation.EnergyLeafNativeOperands

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode ComplexNode CellPolynomials Polynomial Matrix
open Breakdown.CertCell Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellEnergy Breakdown.CellCert.CellFormula
open CellCalculusRecord
open TensorMap (pipeMaps_eval)
open Classical
open private nativeBases from Translation.EnergyLeafNativeOperands
open private meshAt basisMesh_eq from Translation.CellLeafBasisCandidate
noncomputable section

set_option synthInstance.maxHeartbeats 130000

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellCalculusLayout.layout CellCalculusLayout.modeLayout CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles CellCalculusRecord.Fields.toPaper
  CellCalculusRecord.Layout.layouts CellCalculusLayout.modeLayouts CellLayout.Datum

variable {n k : ℕ} {s : RowShift.Layout n} {P : TensorTy} {C : Type}

set_option maxHeartbeats 175000 in
private theorem nativeEnergyBasis_valid (l : FiniteLayout P s k)
    (radial height : (I : Fin n) → TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s I)])
    (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count)
    (hBasis : (l.energyTables radial height w D same K).basis.Matches
      ((l.decodeWithPins w D same).layouts K).bases) :
    let I := K.cast (congrArg CellMesh.count same).symm
    (nativeBases (radial I) (height I) w).Matches (l.toLayout.layouts w I).bases := by
  intro I
  let R := l.decodeWithPins w D same
  have layouts : R.layouts K = l.toLayout.layouts w I :=
    ((l.fields w D same).toPaper_at (l.withCharges w D same) same K).1
  rw [← layouts]
  let B := l.basisCandidate radial height
  let eq := same.symm.trans (basisMesh_eq l radial height w).symm
  let J : Fin n := K.cast (congrArg CellMesh.count eq)
  have index : J = I := Fin.ext rfl
  change (CellBasisCandidate.tables B w J).Matches (R.layouts K).bases at hBasis
  rw [index] at hBasis
  exact hBasis

private theorem harmonicSide_degree
    {m : ℕ} {box : CellBox} {B : CellBases} {modes : Finset ℤ} {L : CellLayout}
    (h : IsHarmonicLayout m box B modes L) : L.degSide + 1 ≤ L.degCoef := by
  obtain ⟨_,_,_,_,valid⟩ := h
  exact valid.degSide_le

private theorem modeSide_degree {m : ℕ} {M : CellMesh} {K : Fin M.count}
    {A A' : CellModeLayouts} (layouts : A = A') (h : IsCellModeLayouts m M K A)
    (label : ℤ × ℤ) (member : label ∈ M.resolved K) :
    (A'.layout label).degSide + 1 ≤ (A'.layout label).degCoef := by
  subst A'
  exact harmonicSide_degree (h.layout_valid label member)

private theorem modeSide_static (s : RowShift.Layout n) (I : Fin n) (label : ℤ × ℤ)
    (raw : Tensor (RowShift.Data s)) :
    let L := CellCalculusLayout.layout s raw I label
    L.degSide + 1 ≤ L.degCoef → (NativeMode s I label).degSide + 1 ≤ (NativeMode s I label).degCoef := by
  intro L h
  let degrees := (s.mesh.cells I).degree label
  have side : L.degSide = degrees.1.toNat := rfl
  have volume : L.degCoef = degrees.2 := rfl
  have valid : degrees.1.toNat + 1 ≤ degrees.2 := by
    rwa [← side, ← volume]
  have nativeSide : (NativeMode s I label).degSide = degrees.1.toNat := rfl
  have nativeVolume : (NativeMode s I label).degCoef = degrees.2 := rfl
  rw [nativeSide, nativeVolume]
  exact valid

set_option maxHeartbeats 175000 in
private theorem nativeEnergySide_valid (l : FiniteLayout P s k)
    (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count)
    (hLayout : IsCellModeLayouts D.azimuthOrder D.mesh K ((l.decodeWithPins w D same).layouts K)) :
    let I := K.cast (congrArg CellMesh.count same).symm
    ∀ ι : (s.mesh.cells I).resolved,
      (NativeMode s I ι.val).degSide + 1 ≤ (NativeMode s I ι.val).degCoef := by
  intro I α
  let R := l.decodeWithPins w D same
  have layouts : R.layouts K = l.toLayout.layouts w I :=
    ((l.fields w D same).toPaper_at (l.withCharges w D same) same K).1
  have geometry := meshAt same.symm K
  have member : α.val ∈ D.mesh.resolved K := geometry.2.symm ▸ α.property
  have valid := modeSide_degree layouts hLayout α.val member
  exact modeSide_static s I α.val (l.toLayout.rowData w) valid

end
end AlpogeBuckmaster.Translation.EnergyLeaf
