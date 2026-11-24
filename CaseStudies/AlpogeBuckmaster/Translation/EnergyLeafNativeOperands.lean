import Translation.EnergyLeafHighForm
import Translation.EnergyLeafPackedLow
import Translation.EnergyLeafMomentPolynomial
import Certificate.EnergyLeafInterval
import Translation.EnergyLeafNativeFaceColumn
import Translation.AssemblyEliminationMatrixProgram
import Translation.CellLeafBasisCandidate
import Translation.CellCalculusRecordRows
import Translation.CellCalculusRecordPins
import Translation.CellReductionCreditNativeDatum
import Translation.AdjointDefectScalars

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode ComplexNode CellPolynomials Polynomial Matrix
open Breakdown.CertCell Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellEnergy Breakdown.CellCert.CellFormula
open CellCalculusRecord
open TensorMap (pipeMaps_eval)
open Classical
open private scalarAt_read from Translation.AdjointDefectScalars
open private selectedRow selectedRow_eval from Translation.CellReductionCreditNativeDatum
open private skeletonRow datum_eq from Translation.CellCalculusRecordCore
noncomputable section

set_option synthInstance.maxHeartbeats 130000

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellCalculusLayout.layout CellCalculusLayout.modeLayout CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles CellCalculusRecord.Fields.toPaper
  CellCalculusRecord.Layout.layouts CellCalculusLayout.modeLayouts

variable {n k : ℕ} {s : RowShift.Layout n} {P : TensorTy} {C : Type}

def MomentWalls.fromMap (f : TensorMap [P] [R0,R0,R0,R0]) : MomentWalls P where
  rLo := f.pipeMaps (.ret (.cons .here .nil))
  rHi := f.pipeMaps (.ret (.cons (.next .here) .nil))
  zLo := f.pipeMaps (.ret (.cons (.next (.next .here)) .nil))
  zHi := f.pipeMaps (.ret (.cons (.next (.next (.next .here))) .nil))

theorem MomentWalls.fromMap_eval (f : TensorMap [P] [R0,R0,R0,R0]) (w : Tensor P)
    (K : CellBox) (h : f.eval (.cons w .nil) = FaceRows.boxWalls K) :
    (MomentWalls.fromMap f).decode w = K := by
  cases K
  simp only [MomentWalls.fromMap, MomentWalls.decode, readReal,pipeMaps_eval,h]
  rfl

def basisRowMap (source : TensorMap [P] [BasisCoefficients count]) (j : Fin (count+1)) :
    TensorMap [P] [Vec (j.val+1)] := source.pipeMaps (selectedRow j)

theorem basisRowMap_eval (source : TensorMap [P] [BasisCoefficients count]) (j : Fin (count+1))
    (w : Tensor P) (x : ℝ) :
    FaceRows.series (project (basisRowMap source j) w) x =
      ∑ i ∈ Finset.range (j.val+1), basisCoefficient (project source w) j.val i * x^i := by
  unfold FaceRows.series basisRowMap project
  rw [pipeMaps_eval, projection_tuple source w]
  simp only [selectedRow_eval]
  change _ = ∑ i ∈ Finset.range (j.val+1), basisCoefficient (project source w) j.val i * x^i
  rw [← Fin.sum_univ_eq_sum_range (fun i => basisCoefficient (project source w) j.val i * x^i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [basisCoefficient, dite_eq_left ⟨j.isLt, i.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩] <;> rfl

private def selectedFloor (l : FiniteLayout P s k) (K : Fin n)
    (ι : (s.mesh.cells K).resolved) (i : Fin 5) : RealMap P :=
  (l.floors K ⟨WeightEnclosure.labelRepresentative ι.val,
    Finset.mem_image_of_mem _ ι.property⟩).pipeMaps (AdjointDefectScalars.scalarAt i)

private theorem selectedFloor_eval (l : FiniteLayout P s k) (K : Fin n)
    (ι : (s.mesh.cells K).resolved) (i : Fin 5) (w : Tensor P) :
    readReal (selectedFloor l K ι i) w = CellLeaf.floorVector l.leaf w K ι.val (vecCoord i) := by
  rw [selectedFloor, MomentPolynomial.readReal_pipe, CellLeaf.floorVector_of_mem _ _ _ _ ι.property]
  exact scalarAt_read _ i _

abbrev NativeMode (s : RowShift.Layout n) (K : Fin n) (ι : ℤ × ℤ) :=
  CellCalculusLayout.layout s (skeletonRow s) K ι

private def sideTests (K : MomentWalls P) (e : Fin 4) (d : ℕ) :
    TensorMap [P] [Vec (d+1)] :=
  if e.val < 2 then intervalTest K.zLo K.zHi d else intervalTest K.rLo K.rHi d

private def modeFace (l : FiniteLayout P s k) (K : Fin n) (ι : (s.mesh.cells K).resolved)
    (radial height : TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s K)])
    (hq : (NativeMode s K ι.val).degSide < FiniteLayout.basisDegree s K + 1)
    (n' : (NativeMode s K ι.val).modes) (e : Fin 4) (a b : Fin 3)
    (j : Fin ((NativeMode s K ι.val).degSide+1)) (d : (NativeMode s K ι.val).Datum) :
    ComplexMap P :=
  let box := l.toLayout.endpoints K
  let w := MomentWalls.fromMap box
  let i := j.castLE (Nat.succ_le_of_lt hq)
  let col := FaceRows.nativeColumn s K ι.val box (sideTests w) d
  FaceRows.strainEntry P j.val (basisRowMap radial i) (basisRowMap height i)
    box col (n'.val * s.rows.azimuthOrder) e a b

/-- Compile the actual Hessian floors and both local contributions for one
resolved mode. The layout determines positions, the parent supplies all numerics. -/
def nativeModeEntry (l : FiniteLayout P s k) (K : Fin n) (ι : (s.mesh.cells K).resolved)
    (radial height : TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s K)])
    (d d' : (NativeMode s K ι.val).Datum) : ComplexMap P :=
  let L := NativeMode s K ι.val
  let W := MomentWalls.fromMap (l.toLayout.endpoints K)
  let p : L.degCoef < FiniteLayout.basisDegree s K + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := fun β => ((s.mesh.cells K).degree β).2) ι.property)
  if q : L.degSide < FiniteLayout.basisDegree s K + 1 then
    let M := finiteComponentMomentMaps W (BasisPolynomialMaps.ofTables radial height L.degCoef L.degSide p q)
    let I := layoutIndex L
    let hi := highEnergyEntry M (Fintype.equivFin _) I.strainSlot
      (fun m e => modeFace l K ι radial height q m ⟨e.val,by omega⟩)
      (fun m e => modeFace l K ι radial height q m ⟨e.val+2,by omega⟩)
      s.rows.azimuthOrder (selectedFloor l K ι 0) (selectedFloor l K ι 1) d d'
    let g := lowGramMap (l.leafField K ι).coefficients
      (slotBasisMap radial L.degCoef p) (slotBasisMap height L.degCoef p) W
    complexAdd hi (lowEnergyEntry I (Fintype.equivFin _) g d d')
  else complexLiteral 0 0

def nativeEntry (l : FiniteLayout P s k) (K : Fin n)
    (radial height : TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s K)]) :
    Native s l.ports k K → Native s l.ports k K → ComplexMap P
  | .inl (.inl ⟨a,d⟩), .inl (.inl ⟨b,e⟩) =>
    if h : b = a then nativeModeEntry l K a radial height d (h ▸ e) else complexLiteral 0 0
  | _,_ => complexLiteral 0 0

/-- The full energy matrix in the native signed-tree variable order. -/
def nativeEnergyFormMap (l : FiniteLayout P s k) (K : Fin n)
    (radial height : TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s K)]) :
    TensorMap [P] [CMat (l.rowCount K) (l.rowCount K)] :=
  AssemblyElimination.matrixEntries fun i j =>
    nativeEntry l K radial height ((l.cellRow K).symm i) ((l.cellRow K).symm j)

private def nativeBases (radial height : TensorMap [P] [BasisCoefficients count]) (w : Tensor P) :
    BasisTables (count+1) := ⟨project radial w,project height w⟩

end
end AlpogeBuckmaster.Translation.EnergyLeaf
