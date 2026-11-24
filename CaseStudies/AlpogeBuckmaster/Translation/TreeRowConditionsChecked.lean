import Translation.TreeRowConditions
import Translation.TreeRowConditionsFlux
import Translation.TreeRowReasonSplit
import Translation.TreeRowReasonNormal

namespace AlpogeBuckmaster.Translation.TreeRowConditions
open Breakdown.CertCell CellCalculus Assembly TreeRowReason
open Breakdown.CellCert.CellFormula (CellDatum)
open Breakdown.CellCert.CellCoordinates (keyOf)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable (W : RowEntry D R T) (K : Fin D.mesh.count) (a : CellVar D.mesh K (R.layouts K))

private abbrev layout := (R.layouts K).layout a.1.1

/-- The selected branch alone supplies the arithmetic and index checks for a row. -/
inductive ReasonChecks (rel : (layout K a).RelIndex → (layout K a).Datum → ℂ) : RowReason T K a → Prop
  | key {rd re im} (pass : KeyChecks W K a rd re im) : ReasonChecks rel (.key rd re im)
  | split {w rad lev lo hi t deg width}
      (coord : T.Slaved ≃ Fin width)
      (side : sideKeyGeom (keyOf (layout K a) a.2) = some (rad,lev,lo,hi,t,deg))
      (geometry : SplitGeometryChecks lo hi w)
      (keys : SplitKeyChecks a.1.1 (keyOf (layout K a) a.2) rad lev w)
      (poly : SplitPolyChecks rad lev lo hi t deg w)
      (row : VectorPasses W K a (splitTarget coord rad lev w)) : ReasonChecks rel (.split w)
  | flux {w} (pass : FluxChecks W K a w) : ReasonChecks rel (.flux w)
  | derived {rows mult} (pass : DerivedChecks W K a rel rows mult) : ReasonChecks rel (.derived rows mult)
  | normal {pcoef pdeg width}
      (q : NormalChoice (R := R) (K := K) a) (coord : T.Slaved ≃ Fin width)
      (datum : a.2 = CellDatum.sideGradient q.mode q.side q.gradientComponent q.degree)
      (bound : pdeg + 1 ≤ (normalLayout R K a).degSide + 2)
      (ranks : NormalRankChecks W q pdeg bound)
      (poly : NormalPolyChecks q.segment q.degree pdeg pcoef q.segment.radial)
      (row : NormalResidualChecks q.segment.radial (normalTables W q coord pcoef pdeg)) :
      ReasonChecks rel (.normal pcoef pdeg)
  | leaf {conj source re im} (pass : LeafChecks W K a conj source re im) :
      ReasonChecks rel (.leaf conj source re im)
  | unused (pass : UnusedChecks W K a) : ReasonChecks rel .unused

attribute [local irreducible] NormalPolyChecks NormalResidualChecks normalTables

set_option maxHeartbeats 550000 in
theorem accounted_of_checks {rel : (layout K a).RelIndex → (layout K a).Datum → ℂ}
    (matched : ∀ ρ d, rel ρ d = (layout K a).relationRow ρ d)
    (valid : IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K))
    (pass : ReasonChecks W K a rel (W.reason K a)) :
    W.Accounted K a := by
  unfold RowEntry.Accounted
  generalize eq : W.reason K a = reason at pass ⊢
  cases pass with
  | key pass => exact key_of_checks W K a pass
  | split coord side geometry keys poly row =>
    exact splitRow_of_checks W K a _ coord side geometry keys poly (row.equal W K a)
  | flux pass => exact flux_of_checks W K a pass
  | derived pass => exact derived_of_checks W K a matched pass
  | @normal pcoef pdeg width q coord datum bound ranks poly row =>
    have geometry : IsHarmonicLayout D.azimuthOrder (D.mesh.box K) (R.layouts K).bases
        {a.1.1.1} (normalLayout R K a) := valid.layout_valid a.1.1 a.1.2
    have indices : NormalIndexChecks W q pdeg :=
      NormalIndexChecks.of_rankChecks (K := K) (d := a) W q pdeg datum bound ranks
    exact normalRow_of_checks (K := K) (d := a) W q coord pcoef pdeg geometry indices poly row
  | leaf pass => exact leaf_of_checks W K a pass
  | unused pass => exact unused_of_checks W K a pass

abbrev RelationTables (R : CellCalculusEntry D) :=
  ∀ K (ι : D.mesh.resolved K), ((R.layouts K).layout ι.1).RelIndex →
    ((R.layouts K).layout ι.1).Datum → ℂ

/-- The global matrix, kernel, and seven row reason tests all concern the
same row embedding in the tree used for assembly. -/
theorem of_reason_checks (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s) (l : RowLayout s d)
    {e : ℝ} (pass : Checks s d l e)
    (valid : ∀ K, IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K))
    (relations : RelationTables R)
    (matched : ∀ K ι ρ a, relations K ι ρ a = ((R.layouts K).layout ι.1).relationRow ρ a)
    (rows : ∀ K a, ReasonChecks (decodeRows s d l) K a (relations K a.1) (l.reason K a)) :
    Assembly.TreeRowConditions D R e (TreeCandidate.decode s d) (decodeRows s d l) := by
  refine of_checks s d l pass valid (fun K a => ?_)
  exact accounted_of_checks (decodeRows s d l) K a (matched K a.1) (valid K) (rows K a)

end
end AlpogeBuckmaster.Translation.TreeRowConditions
