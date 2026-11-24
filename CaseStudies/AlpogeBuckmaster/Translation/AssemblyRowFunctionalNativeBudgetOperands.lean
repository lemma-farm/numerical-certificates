import Translation.AssemblyEntryChecksNativeScalarMaps
import Translation.AssemblyRowFunctionalNativeBudget

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus AssemblyCellBlocks
open TreeCandidate.Packed (realVector)
open CellReductionCredit (ScalarMap scalarAt constant constant_eval)
open AssemblyEntryChecksNative (blockFieldOffset vectorEntry)
noncomputable section

private abbrev Label := ℤ × ℤ

/-- Native arithmetic sources for the row budgets. The first two views read
the existing assembly blocks. The remaining views read the cell and coupling
tables already shared by the model and potential replays. -/
structure RowBudgetOperands (P : TensorTy) (cells : ℕ) where
  cell : Fin cells → Fin 8 → ScalarMap P
  mode : Fin cells → Label → Fin 13 → ScalarMap P
  errors : Fin cells → Fin 5 → ScalarMap P
  long : Fin cells → Bool → ScalarMap P
  leaf : Fin cells → Label → Fin 3 → ScalarMap P
  pairSlack : Fin cells → Label → ScalarMap P
  group : Fin cells → ℕ → Bool → ScalarMap P
  pi : ScalarMap P

def packedCellCost {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (L : Axes D R) (block : Values P (CVec (AssemblyCellBlocks.Packed.width L)))
    (K : Fin D.mesh.count) (i : Fin 8) : ScalarMap P :=
  (block.pipeMaps (realVector (blockFieldOffset L K 14) : Values _ (Vec 8))).pipeMaps (vectorEntry i)

theorem packedCellCost_eval {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (L : Axes D R) (block : Values P (CVec (AssemblyCellBlocks.Packed.width L)))
    (cs : ∀ K, AssemblyCellBlocks.Packed.Codes (L.cell K)) (w : Tensor P)
    (K : Fin D.mesh.count) (i : Fin 8) :
    scalarAt (packedCellCost L block K i) w =
      (AssemblyCellBlocks.Packed.tables L cs block w K).cellScalars (vecCoord i) := by
  change read (packedCellCost L block K i) w (fun j => j.elim0) = _
  rw [packedCellCost, read_pipeMaps, AssemblyEntryChecksNative.vectorEntry_eval, read_pipeMaps]
  rfl

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D}

structure RowBudgetOperands.Matches (s : RowBudgetOperands P D.mesh.count) (w : Tensor P)
    (A : AssemblyEntry D R) (Q : CouplingEntries D R) : Prop where
  cell : ∀ K, let a := A.blocks K; ∀ i,
    scalarAt (s.cell K i) w = ![a.bandSlack, a.rowKappaCost, a.actuatorCost,
      a.actuatorErr, a.errorCost, a.deactCost, a.longLowCost, a.longHighCost] i
  mode : ∀ K ι, let a := A.blocks K; ∀ i : Fin 6,
    scalarAt (s.mode K ι (![0,1,9,10,11,12] i)) w =
      ![a.leakCurl ι, a.leakVel ι, a.leakWeight ι, a.freqCost ι,
        a.bandCurlAllowance ι, a.bandVelAllowance ι] i
  errors : ∀ K, let a := D.modelErrors K; ∀ i,
    scalarAt (s.errors K i) w =
      ![a.velocity, a.velocityHigh, a.vorticity, a.vorticityHigh, a.periodInverse] i
  long : ∀ K b, scalarAt (s.long K b) w =
    if b then (R.long K).errVorticity else (R.long K).errVelocity
  leaf : ∀ K ι i, scalarAt (s.leaf K ι i) w =
    ![(R.leaves K).boxStrain ι, (R.leaves K).boxCurl ι, (R.leaves K).boxVelocity ι] i
  pairSlack : ∀ K ι, scalarAt (s.pairSlack K ι) w = R.pairSlackWeight K ι
  group : ∀ K (g : Fin (Q.potential K).groupCount) b, scalarAt (s.group K g.val b) w =
    if b then (Q.potential K).groupCurl g else (Q.potential K).groupVel g
  pi : scalarAt s.pi w = Real.pi

end
end AlpogeBuckmaster.Translation.AssemblyRows
