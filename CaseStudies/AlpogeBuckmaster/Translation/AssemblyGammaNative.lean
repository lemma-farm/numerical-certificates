import Certificate.AssemblyGammaNativeMoments
import Translation.AssemblyGammaCellLayer
import Translation.AssemblyCellCoverSources
import Translation.PairSurrogateRecord
import Translation.PlaneJoins

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode Breakdown.CertCell CellCalculus Assembly
open AssemblyCellBlocks AssemblyElimination
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable {width : Fin D.mesh.count → ℕ}

abbrev ProjectionCoefficients (k degree : ℕ) := PolyColumns 9 (k+k) degree

/-- Physical coefficients of the kept projection for each resolved mode. -/
structure ProjectionViews (P : TensorTy) (R : CellCalculusEntry D) where
  coefficients : ∀ K (ι : D.mesh.resolved K),
    TensorMap [P] [ProjectionCoefficients k ((R.layouts K).layout ι.val).degCoef]

/-- Read projected moments from the parent that also supplies the assembly,
gamma cost tables, and row range. -/
def ProjectionViews.decode (pr : ProjectionViews P R) (w : Tensor P) : Projections R :=
  fun K ι g c i j =>
    ((pr.coefficients K ι).eval (.cons w .nil)).get .here
      (PlaneJoins.coeffCoord (finProdFinEquiv c) (finSumFinEquiv g) i j)

/-- The finite source, Gram, projection, kept and cost tests are on the
actual assembly and coupling tables projected from the same candidate. -/
abbrev ChecksOn (L : Axes D R) (w : Tables L) (s : PackedSeeds P L T) (p : Tensor P)
    (profiles : Profiles D degree) (projection : ProjectionViews P R)
    (columns : ∀ K, RangeColumn T K ≃ Fin (width K)) : Prop :=
  Checks (decodePackedEntries L w s p).assembly (decodePackedEntries L w s p).coupling.pairing
    profiles (projection.decode p) (bandFields L w) (rowColumns s.rows columns) (fun K => (L.cell K).modes)

/-- Native pairing on the shared packed coupling, with the same real row
columns as the elimination check. -/
theorem pairing_on_packed_entries (L : Axes D R) (w : Tables L) (s : PackedSeeds P L T) (p : Tensor P)
    (profiles : Profiles D degree) (projection : ProjectionViews P R)
    (columns : ∀ K, RangeColumn T K ≃ Fin (width K))
    (mesh : IsCellMesh D.mesh) (cell : CellCalculusConditions D R)
    (profileMatch : profiles.AEMatches R) (bandMatch : profiles.ExactBand R)
    (checks : ChecksOn L w s p profiles projection columns) :
    let Y := decodePackedEntries L w s p
    PairingConditions D R Y.assembly Y.coupling.pairing (InRowRange Y.rows) := by
  exact pairing_on_decoded_entries L w (s.decode p) (AssemblyCouplingPacked.gammaTable s.coupling p)
    profiles (projection.decode p) columns mesh cell profileMatch bandMatch (s.pairing_eq w p) checks

end
end AlpogeBuckmaster.Translation.AssemblyGamma

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates Breakdown.CertCell CellCalculus Assembly AssemblyElimination
open CellCalculusRecord AssemblyGamma
open Breakdown.CellCert.GivenFields (ChartParams)
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1300000

variable {P : TensorTy} {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k (Fin c) e m) (same : l.toLayout.mesh w = D.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k) (g : CoverViews P n e m ext)
    (weights : WeightEnclosure.Layout weightWidth c e m) (chart : ChartParams)
    (far : FarField.Layout ext n c e m) (farData : TensorMap [P] [ComplexNode.CVec ext])
local notation "Q" => l.withCharges w D same
local notation "R" => l.decodeWithPins w D same

/-- Pairing on the native cell layer with its true pin fields. Finite bulk
coefficient comparisons give the moment identity. The band source uses the
exact closed-cell pin evaluation. -/
theorem CoverViews.pairing_of_checks {T : TreeEntry Q R} {rangeWidth : Fin D.mesh.count → ℕ}
    (rows : RowEntry Q R T)
    (closed : ∀ i, (D.actuatorValues i).IsConjugateClosed D.mesh.box)
    (projection : ProjectionViews P R) (columns : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K))
    (pin : Instance.IsPinInstance Q) (azimuth : 0 < D.azimuthOrder) (cell : CellCalculusConditions Q R)
    (bulk : PairSurrogate.PinBulkChecks (l.profiles w Q same))
    (band : PairSurrogate.PinBandZeroChecks (l.profiles w Q same))
    (checks : ChecksOn (p.axes l w D same) (v.blockTables l w D same)
      (g.seeds l w D same v weights chart far farData rows closed) w (l.profiles w Q same) projection columns) :
    let Y := g.entries l w D same v weights chart far farData rows closed
    PairingConditions Q R Y.assembly Y.coupling.pairing (InRowRange Y.rows) := by
  obtain ⟨profileMatch, bandMatch⟩ := PairSurrogate.gammaProfiles_on_record l w D same pin azimuth bulk band
  exact pairing_on_packed_entries _ _ _ w (l.profiles w Q same) projection columns
    pin.mesh_valid cell profileMatch bandMatch checks

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
