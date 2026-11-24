import Translation.AssemblyRowFunctionalNativeCross
import Translation.AssemblyRowFunctionalNativeProjection
import Translation.AssemblyRowMapQuadrature
import Translation.AssemblyCellLayer

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode Matrix
open Breakdown.CertCell CellCalculus Assembly AssemblyElimination AssemblyRows
open TreeGauge (EntriesVanish productValue productValue_at)
open private PolynomialDifferenceCheck from Translation.AssemblyCellLayerProjectionReplay
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable (L : Axes D R) (W : Tables L) (s : Seeds D R T)
variable {count rangeWidth : Fin D.mesh.count → ℕ}

local notation "A" => CellLayerEntries.assembly (decodeEntries L W s)
local notation "degrees" => gatheredCrossBounds A

private theorem pairCoord_eta {m n : ℕ} (o : Coord [m,n]) :
    pairCoord (o 0) (o 1) = o := by
  funext x
  exact Fin.cases rfl (fun x => Fin.cases rfl (fun x => x.elim0) x) x

/-- The difference uses the raw rectangular row-map block and the finite
quadrature table on the very same variable addresses. -/
def nativeRowMapResidual
    (basis : ∀ K, EnergyLeaf.BasisTables (count K))
    (column : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K)) (K : Fin D.mesh.count) :
    Tensor (CMat (L.cell K).rows (rangeWidth K)) :=
  let actual := (W K).rowMap
  let exactMap := finiteRowFunctionalMatrix degrees basis K
  let diff : Tensor (CMat (L.cell K).rows (L.cell K).vars) :=
    fun o => actual o - exactMap (o 0) ((L.var K).symm (o 1))
  let range : Tensor (CMat (L.cell K).vars (rangeWidth K)) :=
    fun o => rowRangeMatrixWithHead s.rows K (finiteHeadUnit K)
      ((L.var K).symm (o 0)) ((column K).symm (o 1))
  productValue diff range

theorem nativeRowMapResidual_eq
    (basis : ∀ K, EnergyLeaf.BasisTables (count K))
    (column : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K)) (K : Fin D.mesh.count) :
    nativeRowMapResidual L W s basis column K =
      (fun o =>
        letI := T.slavedFintype
        ((((A).blocks K).rowMap - finiteRowFunctionalMatrix degrees basis K) *
          rowRangeMatrixWithHead s.rows K (finiteHeadUnit K)) (o 0) ((column K).symm (o 1))) := by
  funext o
  unfold nativeRowMapResidual
  obtain ⟨i, j, rfl⟩ : ∃ i j, pairCoord i j = o := ⟨o 0, o 1, pairCoord_eta o⟩
  rw [productValue_at]
  change (∑ v : Fin (L.cell K).vars,
      ((W K).rowMap (pairCoord i v) - finiteRowFunctionalMatrix degrees basis K i ((L.var K).symm v)) *
        rowRangeMatrixWithHead s.rows K (finiteHeadUnit K) ((L.var K).symm v) ((column K).symm j)) =
    ∑ v : CellVars D R K, (((A).blocks K).rowMap i v - finiteRowFunctionalMatrix degrees basis K i v) *
      rowRangeMatrixWithHead s.rows K (finiteHeadUnit K) v ((column K).symm j)
  rw [← (L.var K).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  have eq : ((A).blocks K).rowMap i ((L.var K).symm v) = (W K).rowMap (pairCoord i v) := by
    change (W K).rowMap (pairCoord i (L.var K ((L.var K).symm v))) = _
    rw [Equiv.apply_symm_apply]
  change ((W K).rowMap (pairCoord i v) - _) * _ =
    (((A).blocks K).rowMap i ((L.var K).symm v) - _) * _
  rw [eq]

/-- Zero-extended raw band coefficients are compared with the contraction of
the actual row test and both actual model slots. -/
def nativeBandResidual
    (K : Fin D.mesh.count) (i : Fin (L.cell K).rows) (ι : D.mesh.band K) (j : Fin 12) :
    let d := max (L.cell K).degree (gatheredCrossDegree A K + gatheredCrossDegree A K)
    Tensor (CMat (d+1) (d+1)) :=
  fun o =>
    crossPad (ofCoeff (coefficients (L.cell K) (W K).rowBand ι.1 i j)) (le_max_left ..) (o 0) (o 1) -
    crossPad (ofCoeff (rowCrossCoefficients degrees K i ι.1 (Finset.mem_union_left _ ι.2) j))
      (le_max_right ..) (o 0) (o 1)

private abbrev powerCount (d : ℕ) := (d+1)*(d+1)

private def gramTable (K : Breakdown.CellCert.CellAnalysis.CellBox) (d : ℕ) :
    Tensor (CMat (powerCount d) (powerCount d)) :=
  fun o => projectionGram K d ((projectionIndex d).symm (o 0)) ((projectionIndex d).symm (o 1))

/-- A weighted moment column minus the finite matrix product of Gram and low terms. -/
def normalResidual (K : Breakdown.CellCert.CellAnalysis.CellBox) (P : CellPoly)
    (d : ℕ) (low : ProjectionPower d → ℂ) : Tensor (CMat (powerCount d) 1) :=
  let c : Tensor (CMat (powerCount d) 1) := fun o => low ((projectionIndex d).symm (o 0))
  fun o => projectionLoad K P d ((projectionIndex d).symm (o 0)) - productValue (gramTable K d) c o

def inverseResidual (K : Breakdown.CellCert.CellAnalysis.CellBox) (d : ℕ)
    (inv : Matrix (ProjectionPower d) (ProjectionPower d) ℂ) :
    Tensor (CMat (powerCount d) (powerCount d)) :=
  let left : Tensor (CMat (powerCount d) (powerCount d)) :=
    fun o => inv ((projectionIndex d).symm (o 0)) ((projectionIndex d).symm (o 1))
  fun o => productValue left (gramTable K d) o -
    (1 : Matrix (ProjectionPower d) (ProjectionPower d) ℂ)
      ((projectionIndex d).symm (o 0)) ((projectionIndex d).symm (o 1))

theorem projectionChecks_of_native {K : Breakdown.CellCert.CellAnalysis.CellBox} {P : CellPoly}
    {d : ℕ} {low : ProjectionPower d → ℂ}
    {inv : Matrix (ProjectionPower d) (ProjectionPower d) ℂ}
    (normal : EntriesVanish (normalResidual K P d low))
    (inverse : EntriesVanish (inverseResidual K d inv)) : ProjectionChecks K P d low inv := by
  constructor
  · convert normal using 1
    funext o
    unfold normalResidual
    obtain ⟨i, j, rfl⟩ : ∃ i j, pairCoord i j = o := ⟨o 0, o 1, pairCoord_eta o⟩
    rw [productValue_at]
    let a := (projectionIndex d).symm i
    change projectionLoad K P d a - (∑ u : ProjectionPower d, projectionGram K d a u * low u) =
      projectionLoad K P d a - ∑ j : Fin (powerCount d),
        projectionGram K d a ((projectionIndex d).symm j) * low ((projectionIndex d).symm j)
    rw [← (projectionIndex d).symm.sum_comp]
  · convert inverse using 1
    funext o
    unfold inverseResidual
    obtain ⟨i, j, rfl⟩ : ∃ i j, pairCoord i j = o := ⟨o 0, o 1, pairCoord_eta o⟩
    rw [productValue_at]
    let a := (projectionIndex d).symm i
    let b := (projectionIndex d).symm j
    let idEntry := (1 : Matrix (ProjectionPower d) (ProjectionPower d) ℂ) a b
    change (∑ u : ProjectionPower d, inv a u * projectionGram K d u b) - idEntry =
      (∑ j : Fin (powerCount d), inv a ((projectionIndex d).symm j) *
        projectionGram K d ((projectionIndex d).symm j) b) - idEntry
    rw [← (projectionIndex d).symm.sum_comp]

/-- Every term in these residuals is gathered from the decoded entry, the same
basis and row range, or the low and inverse views of the same parent tensor. -/
structure RowReplayChecks
    (basis : ∀ K, EnergyLeaf.BasisTables (count K))
    (column : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K))
    (projected : TailProjectionTables A) : Prop where
  band : ∀ K i ι j, EntriesVanish (nativeBandResidual L W s K i ι j)
  rowMap : ∀ K, EntriesVanish (nativeRowMapResidual L W s basis column K)
  normal : ∀ K i (ι : D.mesh.resolved K) j,
    EntriesVanish (normalResidual (D.mesh.box K) (tailSourcePoly degrees K i ι j)
      (projectedDegree R K ι.1 (decide (j.val < 9))) (projected.low K i ι j))
  inverse : ∀ K (ι : D.mesh.resolved K) (strain : Bool),
    EntriesVanish (inverseResidual (D.mesh.box K) (projectedDegree R K ι.1 strain)
      (projected.inverse K ι strain))
  bulk : ∀ K i (ι : D.mesh.resolved K) j,
    PolynomialDifferenceCheck (tailPoly L W K i ι.1 j) (tailSourcePoly degrees K i ι j)
      (physicalCoefficients (D.mesh.box K) (projected.low K i ι j))

variable {L W s}
variable {basis : ∀ K, EnergyLeaf.BasisTables (count K)}
variable {column : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K)}

theorem RowReplayChecks.bandChecks {projected : TailProjectionTables (decodeEntries L W s).assembly}
    (h : RowReplayChecks L W s basis column projected) :
    BandCrossChecks degrees (bandFields L W) := h.band

theorem RowReplayChecks.tailChecks {projected : TailProjectionTables (decodeEntries L W s).assembly}
    (h : RowReplayChecks L W s basis column projected) :
    TailProjectionChecks (L := L) (w := W) degrees projected :=
  ⟨fun K i ι j => projectionChecks_of_native (h.normal K i ι j)
    (h.inverse K ι (decide (j.val < 9))), h.bulk⟩

theorem RowReplayChecks.rowMapChecks {projected : TailProjectionTables (decodeEntries L W s).assembly}
    (h : RowReplayChecks L W s basis column projected) :
    FiniteRowMapChecks degrees basis s.rows rangeWidth column := by
  intro K
  exact (congrArg EntriesVanish (nativeRowMapResidual_eq L W s basis column K)).mp (h.rowMap K)

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
