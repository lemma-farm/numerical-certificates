import Translation.AssemblyRowFunctionalNativeReplay
import Translation.AssemblyRowFunctionalNativeRowMap
import Translation.AssemblyEntryChecksNativeBlockMaps

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed

open Breakdown.CertCell CellCalculus Assembly AssemblyRows AssemblyElimination
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable (L : Axes D R) (codes : ∀ K, Codes (L.cell K)) (s : Seeds D R T)
variable (block : Values P (CVec (width L))) (w : Tensor P)
variable {count rangeWidth : Fin D.mesh.count → ℕ}
variable (basis : ∀ K, EnergyLeaf.BasisTables (count K))
variable (column : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K))

local notation "W" => tables L codes block w
local notation "A" => CellLayerEntries.assembly (decodeEntries L W s)

/-- Run the rectangular row-map residual using the stored assembly block and the
two independently computed quadrature and real-range maps. -/
def packedRowMapCheck (K : Fin D.mesh.count)
    (exactRow : Values P (CMat (L.cell K).rows (L.cell K).vars))
    (range : Values P (CMat (L.cell K).vars (rangeWidth K))) :=
  RowMapProgram.check (AssemblyEntryChecksNative.rowMapView L block K) exactRow range

theorem packedRowMapCheck_sound (K : Fin D.mesh.count)
    (exactRow : Values P (CMat (L.cell K).rows (L.cell K).vars))
    (range : Values P (CMat (L.cell K).vars (rangeWidth K)))
    (rowEval : read exactRow w = fun o =>
      finiteRowFunctionalMatrix (gatheredCrossBounds A) basis K (o 0) ((L.var K).symm (o 1)))
    (rangeEval : read range w = fun o =>
      rowRangeMatrixWithHead s.rows K (finiteHeadUnit K) ((L.var K).symm (o 0))
        ((column K).symm (o 1)))
    (pass : ∀ ε > 0, (packedRowMapCheck L block K exactRow range).Mem w (tests (fun _ : Fin 0 => 0) ε)) :
    TreeGauge.EntriesVanish (nativeRowMapResidual L W s basis column K) := by
  have hz := RowMapProgram.check_sound _ exactRow range w pass
  have raw : read (AssemblyEntryChecksNative.rowMapView L block K) w = (W K).rowMap := by
    rw [AssemblyEntryChecksNative.rowMapView_eval L block codes s w K]
    funext o
    let i : Fin (L.cell K).rows := o 0
    let j : Fin (L.cell K).vars := o 1
    change (W K).rowMap (pairCoord i (L.var K ((L.var K).symm j))) = _
    have eta : pairCoord i j = o := by
      funext t
      exact Fin.cases rfl (fun t => Fin.cases rfl (fun t => t.elim0) t) t
    exact congrArg (fun x : Fin (L.cell K).vars => (W K).rowMap (pairCoord i x))
      ((L.var K).apply_symm_apply j) |>.trans (congrArg (W K).rowMap eta)
  rw [raw, rowEval, rangeEval] at hz
  exact hz

set_option maxHeartbeats 850000 in
/-- The static compiler may choose any common coefficient degree large enough
for the gathered tests and model. -/
theorem packedRowMapCheck_finite {degree : Fin D.mesh.count → ℕ}
    (bounds : CrossDegreeBounds A degree)
    (exactRow : ∀ K, Values P (CMat (L.cell K).rows (L.cell K).vars))
    (range : ∀ K, Values P (CMat (L.cell K).vars (rangeWidth K)))
    (rowEval : ∀ K, read (exactRow K) w = fun o =>
      finiteRowFunctionalMatrix bounds basis K (o 0) ((L.var K).symm (o 1)))
    (rangeEval : ∀ K, read (range K) w = fun o =>
      rowRangeMatrixWithHead s.rows K (finiteHeadUnit K) ((L.var K).symm (o 0))
        ((column K).symm (o 1)))
    (pass : ∀ K ε, 0 < ε → (packedRowMapCheck L block K (exactRow K) (range K)).Mem w
      (tests (fun _ : Fin 0 => 0) ε)) :
    FiniteRowMapChecks bounds basis s.rows rangeWidth column := by
  intro K
  have h := RowMapProgram.check_sound _ (exactRow K) (range K) w (pass K)
  rw [AssemblyEntryChecksNative.rowMapView_eval L block codes s w K, rowEval K, rangeEval K] at h
  letI := T.slavedFintype
  let B := (A).blocks K
  let rangeTable (o : Coord [(L.cell K).vars,rangeWidth K]) :=
    rowRangeMatrixWithHead s.rows K (finiteHeadUnit K) ((L.var K).symm (o 0)) ((column K).symm (o 1))
  let difference (o : Coord [(L.cell K).rows,(L.cell K).vars]) :=
    B.rowMap (o 0) ((L.var K).symm (o 1)) -
      finiteRowFunctionalMatrix bounds basis K (o 0) ((L.var K).symm (o 1))
  let result (o : Coord [(L.cell K).rows,rangeWidth K]) :=
    ((B.rowMap - finiteRowFunctionalMatrix bounds basis K) *
      rowRangeMatrixWithHead s.rows K (finiteHeadUnit K)) (o 0) ((column K).symm (o 1))
  have eq : result = TreeGauge.productValue difference rangeTable := by
    funext o
    let i : Fin (L.cell K).rows := o 0
    let j : Fin (rangeWidth K) := o 1
    have eta : pairCoord i j = o := by
      funext x
      exact Fin.cases rfl (fun x => Fin.cases rfl (fun x => x.elim0) x) x
    rw [← eta, TreeGauge.productValue_at]
    change (∑ v : CellVars D R K, (B.rowMap i v - finiteRowFunctionalMatrix bounds basis K i v) *
        rowRangeMatrixWithHead s.rows K (finiteHeadUnit K) v ((column K).symm j)) =
      ∑ v : Fin (L.cell K).vars,
        (B.rowMap i ((L.var K).symm v) - finiteRowFunctionalMatrix bounds basis K i ((L.var K).symm v)) *
          rowRangeMatrixWithHead s.rows K (finiteHeadUnit K) ((L.var K).symm v) ((column K).symm j)
    exact ((L.var K).symm.sum_comp _).symm
  exact (congrArg TreeGauge.EntriesVanish eq.symm).mp h

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
