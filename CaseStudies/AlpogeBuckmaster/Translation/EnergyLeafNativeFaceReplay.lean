import Translation.EnergyLeafNativeOperands
import Translation.EnergyLeafInterval
import Translation.EnergyLeafNativeFaceRows

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode ComplexNode CellPolynomials Polynomial Matrix
open Breakdown.CertCell Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellEnergy Breakdown.CellCert.CellFormula
open CellCalculusRecord
open TensorMap (pipeMaps_eval)
open Classical
open private datum_eq from Translation.CellCalculusRecordCore
open private nativeBases modeFace sideTests from Translation.EnergyLeafNativeOperands
noncomputable section

set_option synthInstance.maxHeartbeats 130000

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellCalculusLayout.layout CellCalculusLayout.modeLayout CellMesh.decodeMesh
  CellCalculusRecord.Layout.layouts CellCalculusLayout.modeLayouts CellLayout.Datum

variable {n k : ℕ} {s : RowShift.Layout n} {P : TensorTy} {C : Type}

private abbrev faceDatum (s : RowShift.Layout n) (K : Fin n) (label : ℤ × ℤ) :=
  let cell := s.mesh.cells K
  let side := CellCalculusLayout.sideCount cell.axis
  let corner := CellCalculusLayout.cornerCount cell.axis
  CellDatum {label.1} (cell.degree label).2 (cell.degree label).1.toNat side side corner

private theorem nativeDatum_cast (s : RowShift.Layout n) (K : Fin n) (label : ℤ × ℤ)
    (raw : Tensor (RowShift.Data s)) (d : faceDatum s K label) :
    (cast (datum_eq s (fun _ => 0) raw K label) d : faceDatum s K label) = d := by
  let e : faceDatum s K label = faceDatum s K label := datum_eq s (fun _ => 0) raw K label
  exact cast_eq e d

private theorem sideTests_matches (walls : TensorMap [P] FaceRows.Walls) (box : CellBox)
    (w : Tensor P) (hBox : IsCellBox box) (hw : walls.eval (.cons w .nil) = FaceRows.boxWalls box)
    (f : Fin 4) (deg : ℕ) (i : Fin (deg+1)) :
    FaceRows.selected (sideTests (MomentWalls.fromMap walls) f deg) w (vecCoord i) =
      (CellCalculusLayout.face box CellCalculusLayout.intervalCoef f).testCoef deg i.val := by
  let W := MomentWalls.fromMap walls
  have hW : W.decode w = box := MomentWalls.fromMap_eval walls w box hw
  have hrl : readReal W.rLo w = box.r₁ := congrArg CellBox.r₁ hW
  have hrh : readReal W.rHi w = box.r₂ := congrArg CellBox.r₂ hW
  have hzl : readReal W.zLo w = box.z₁ := congrArg CellBox.z₁ hW
  have hzh : readReal W.zHi w = box.z₂ := congrArg CellBox.z₂ hW
  by_cases he : f.val < 2
  · have order : readReal W.zLo w < readReal W.zHi w := by rw [hzl,hzh]; exact hBox.z_order.2
    rw [sideTests, ite_eq_left he]
    change ((intervalTest W.zLo W.zHi deg).eval (.cons w .nil)).get .here (vecCoord i) = _
    rw [intervalTest_eval _ _ _ _ order, hzl,hzh]
    simp [CellCalculusLayout.face, he]
  · have order : readReal W.rLo w < readReal W.rHi w := by rw [hrl,hrh]; exact hBox.r_order.2
    rw [sideTests, ite_eq_right he]
    change ((intervalTest W.rLo W.rHi deg).eval (.cons w .nil)).get .here (vecCoord i) = _
    rw [intervalTest_eval _ _ _ _ order, hrl,hrh]
    simp [CellCalculusLayout.face, he]

private theorem basis_volume_matches (L : CellLayout) (w : Tensor P)
    (radial height : TensorMap [P] [BasisCoefficients count]) (row : Fin (count+1))
    (walls : TensorMap [P] FaceRows.Walls)
    (hw : walls.eval (.cons w .nil) = FaceRows.boxWalls L.box)
    (vb : (nativeBases radial height w).Matches L.bases) :
    FaceRows.VolumeMatches w L row.val (basisRowMap radial row) (basisRowMap height row) walls := by
  let B := (nativeBases radial height w).decode
  refine ⟨?_,?_,hw⟩
  · funext x
    change FaceRows.series (project (basisRowMap radial row) w) x = _
    rw [basisRowMap_eval]
    change B.radialPoly row.val x = L.bases.radialPoly row.val x
    rw [← radialPoly_eval, ← radialPoly_eval, BasisTables.radialPoly_eq vb row.isLt]
  · funext x
    change FaceRows.series (project (basisRowMap height row) w) x = _
    rw [basisRowMap_eval]
    change B.heightPoly row.val x = L.bases.heightPoly row.val x
    rw [← heightPoly_eval, ← heightPoly_eval, BasisTables.heightPoly_eq vb row.isLt]

private theorem read_face_value (program : ComplexMap P) (w : Tensor P) :
    readComplex program w = FaceRows.value program w := rfl

set_option maxHeartbeats 150000 in
private theorem modeFace_eval (l : FiniteLayout P s k) (K : Fin n) (ι : (s.mesh.cells K).resolved)
    (radial height : TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s K)])
    (hq : (NativeMode s K ι.val).degSide < FiniteLayout.basisDegree s K + 1)
    (w : Tensor P) (hBox : IsCellBox ((l.toLayout.mesh w).box K))
    (hBasis : (nativeBases radial height w).Matches (l.toLayout.layouts w K).bases)
    (n' : ({ι.val.1} : Finset ℤ)) (e : Fin 4) (a b : Fin 3)
    (j : Fin (((s.mesh.cells K).degree ι.val).1.toNat+1)) (d : faceDatum s K ι.val) :
    let L := (l.toLayout.layouts w K).layout ι.val
    readComplex (modeFace l K ι radial height hq n' e a b j d) w =
      L.strainFaceRow n' e a b j.val d := by
  intro L
  let walls := l.toLayout.endpoints K
  let W := MomentWalls.fromMap walls
  let row := j.castLE (Nat.succ_le_of_lt hq)
  have box : IsCellBox L.box := hBox
  have hw : walls.eval (.cons w .nil) = FaceRows.boxWalls L.box := l.toLayout.endpoints_eq w K
  have tests := sideTests_matches walls L.box w box hw
  have vol := basis_volume_matches L w radial height row walls hw hBasis
  have col := FaceRows.nativeColumn_matches s K ι.val (l.toLayout.rowData w) w walls
    (sideTests W) d n' box hw tests
  let d' := cast (datum_eq s (fun _ => 0) (l.toLayout.rowData w) K ι.val) d
  let data := FaceRows.nativeColumn s K ι.val walls (sideTests W) d
  let program := FaceRows.strainEntry P j.val (basisRowMap radial row) (basisRowMap height row)
    walls data (n'.val * L.order) e a b
  have program_eq : modeFace l K ι radial height hq n' e a b j d = program := rfl
  have value : FaceRows.value program w = L.strainFaceRow n' e a b j.val d' :=
    FaceRows.strainEntry_eval w L d' n' e a b j.val
      (basisRowMap radial row) (basisRowMap height row) walls data vol col
  exact (congrArg (fun p => readComplex p w) program_eq).trans ((read_face_value program w).trans
    (value.trans (congrArg (L.strainFaceRow n' e a b j.val)
      (nativeDatum_cast s K ι.val (l.toLayout.rowData w) d))))

end
end AlpogeBuckmaster.Translation.EnergyLeaf
