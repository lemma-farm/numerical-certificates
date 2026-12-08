import Translation.AssemblyGamma
import Translation.AssemblyCellLayer
import Translation.AssemblyEliminationHead

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open Breakdown.CertCell Assembly CellCalculus Matrix
open AssemblyElimination AssemblyCellBlocks
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable {width : Fin D.mesh.count → ℕ}

/-- These are the same real columns used by the finite elimination tables. -/
def rowColumns (W : RowEntry D R T)
    (e : ∀ K, RangeColumn T K ≃ Fin (width K)) (K : Fin D.mesh.count) :
    Matrix (CellVars D R K) (Fin (width K)) ℂ :=
  (rowRangeMatrixWithHead W K (finiteHeadUnit K)).submatrix id (e K).symm

/-- Assemble the pairing conditions on the decoded signed row columns. -/
theorem pairing_on_rows (L : Axes D R) (w : Tables L)
    (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)
    (rows : RowEntry D R T) (g : ∀ K, GammaTable (Fintype.card (L.cell K).modes) k)
    (P : Profiles D degree) (pr : Projections R)
    (e : ∀ K, RangeColumn T K ≃ Fin (width K))
    (mesh : IsCellMesh D.mesh) (cell : CellCalculusConditions D R) (hp : P.AEMatches R) (bandExact : P.ExactBand R)
    (check : Checks (decodeAssembly L w actuatorModel) (decodePairing L g) P pr
      (bandFields L w) (rowColumns rows e) (fun K => (L.cell K).modes)) :
    PairingConditions D R (decodeAssembly L w actuatorModel) (decodePairing L g) (InRowRange rows) := by
  refine pairingConditions_of_decoded_checks L w actuatorModel g P pr (rowColumns rows e)
    (InRowRange rows) mesh cell hp bandExact ?_ check
  intro K x hx
  have h : finiteHeadUnit (R := R) K = headUnit D R K :=
    funext fun ι => finiteHeadUnit_eq K ι (cell.layouts_valid K)
  simpa only [rowColumns, h, rowRangeMatrix] using rowRange_covers rows K (e K) x hx

/-- The pairing comparison can enter the cell-layer collector on the same
decoded assembly, coupling entry, and rows as elimination. -/
theorem pairing_on_decoded_entries (L : Axes D R) (w : Tables L) (s : Seeds D R T)
    (g : ∀ K, GammaTable (Fintype.card (L.cell K).modes) k)
    (P : Profiles D degree) (pr : Projections R)
    (e : ∀ K, RangeColumn T K ≃ Fin (width K))
    (mesh : IsCellMesh D.mesh) (cell : CellCalculusConditions D R) (hp : P.AEMatches R) (bandExact : P.ExactBand R)
    (coupling : s.coupling.pairing = decodePairing L g)
    (check : Checks (decodeEntries L w s).assembly (decodePairing L g) P pr
      (bandFields L w) (rowColumns s.rows e) (fun K => (L.cell K).modes)) :
    PairingConditions D R (decodeEntries L w s).assembly (decodeEntries L w s).coupling.pairing
      (InRowRange (decodeEntries L w s).rows) := by
  change PairingConditions D R (decodeAssembly L w s.actuatorModel) s.coupling.pairing (InRowRange s.rows)
  rw [coupling]
  exact pairing_on_rows L w s.actuatorModel s.rows g P pr e mesh cell hp bandExact check

end
end AlpogeBuckmaster.Translation.AssemblyGamma
