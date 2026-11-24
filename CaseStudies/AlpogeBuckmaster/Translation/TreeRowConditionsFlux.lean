import Translation.TreeRowConditionsReasons

namespace AlpogeBuckmaster.Translation.TreeRowConditions
open Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellFormula (CellDatum)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable (W : RowEntry D R T) (K : Fin D.mesh.count) (a : CellVar D.mesh K (R.layouts K))

private abbrev layout := (R.layouts K).layout a.1.1

private def streamDifference (w : FluxChoice T) : T.Slaved → ℂ :=
  partVec (w.endRe 1) (w.endIm 1) w.evaluation.conj -
    partVec (w.endRe 0) (w.endIm 0) w.evaluation.conj

private def radialFlux (s : Fin (layout K a).segCount) (w : FluxChoice T) : T.Slaved → ℂ :=
  let S := (layout K a).segment s
  ((-(S.testCoef 0 0 / S.level) : ℝ) : ℂ) • streamDifference w

private def axialFlux (n : (layout K a).modes) (s : Fin (layout K a).segCount)
    (w : FluxChoice T) : T.Slaved → ℂ :=
  let S := (layout K a).segment s
  (((S.testCoef 0 0 / S.testCoef 1 0 : ℝ)) : ℂ) •
    (W.rowVec K ⟨a.1,CellDatum.sideVelocity n s 2 ⟨1,by omega⟩⟩ -
      (S.testCoef 1 1 : ℂ) • streamDifference w)

/-- Check the reconstructed radial or axial flux row on the selected native face. -/
def FluxSideChecks (n : (layout K a).modes) (s : Fin (layout K a).segCount) (w : FluxChoice T) : Prop :=
  ((((layout K a).segment s).radial = true ∧ a.2 = CellDatum.sideVelocity n s 0 ⟨0,by omega⟩ ∧
      0 < ((layout K a).segment s).level ∧ VectorPasses W K a (radialFlux K a s w)) ∨
     (((layout K a).segment s).radial = false ∧ a.2 = CellDatum.sideVelocity n s 2 ⟨0,by omega⟩ ∧
      ((layout K a).segment s).testCoef 1 0 ≠ 0 ∧
      W.rank K ⟨a.1,CellDatum.sideVelocity n s 2 ⟨1,by omega⟩⟩ < W.rank K a ∧
      ¬ (W.reason K ⟨a.1,CellDatum.sideVelocity n s 2 ⟨1,by omega⟩⟩).IsUnused ∧
      VectorPasses W K a (axialFlux W K a n s w)))

/-- A flux row chooses a mode-zero face and checks its endpoint parts and the
reconstructed slaved vector. The axial branch checks its earlier source row. -/
def FluxChecks (w : FluxChoice T) : Prop :=
  ((w.evaluation.label = a.1.1 ∧ w.evaluation.conj = false) ∨
    (w.evaluation.label = -a.1.1 ∧ w.evaluation.conj = true)) ∧ w.evaluation.sign = 1 ∧
  ∃ (n : (layout K a).modes) (s : Fin (layout K a).segCount), (n : ℤ) = 0 ∧
    (∀ e : Fin 2,
      PartBound T w.evaluation.label (.stream (streamEnds ((layout K a).segment s) e)) false (w.endRe e) ∧
      PartBound T w.evaluation.label (.stream (streamEnds ((layout K a).segment s) e)) true (w.endIm e)) ∧
    FluxSideChecks W K a n s w

theorem flux_of_checks {w : FluxChoice T} (pass : FluxChecks W K a w) : W.FluxRow K a w := by
  obtain ⟨evaluation,sign,n,s,frequency,parts,side⟩ := pass
  refine ⟨evaluation,sign,n,s,frequency,parts,?_⟩
  rcases side with ⟨rad,datum,pos,row⟩ | ⟨ax,datum,coef,rank,used,row⟩
  · exact Or.inl ⟨rad,datum,pos,row.equal W K a⟩
  · exact Or.inr ⟨ax,datum,coef,rank,used,row.equal W K a⟩

end
end AlpogeBuckmaster.Translation.TreeRowConditions
