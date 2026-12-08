import Translation.TreeGaugeKernel
import Translation.TreeRowConditionsConjugate

namespace AlpogeBuckmaster.Translation.TreeRowConditions
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell CellCalculus Assembly
open TreeGauge (EntriesVanish)
open Breakdown.CellCert.CellFormula (CellDatum)
open Breakdown.CellCert.CellCoordinates (keyOf)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable (W : RowEntry D R T) (K : Fin D.mesh.count) (a : CellVar D.mesh K (R.layouts K))

/-- Compare a reconstructed vector with the stored slaved row. -/
def VectorPasses (target : T.Slaved → ℂ) : Prop :=
  letI := T.slavedFintype
  let e := Fintype.equivFin T.Slaved
  EntriesVanish (fun o : Coord [Fintype.card T.Slaved,1] =>
    W.rowVec K a (e.symm (o 0)) - target (e.symm (o 0)))

theorem VectorPasses.equal {target : T.Slaved → ℂ} (pass : VectorPasses W K a target) :
    W.rowVec K a = target := by
  let _ : Fintype T.Slaved := T.slavedFintype
  let e := Fintype.equivFin T.Slaved
  funext j
  have h := pass.at (e j) (0 : Fin 1)
  change W.rowVec K a (e.symm (e j)) - target (e.symm (e j)) = 0 at h
  rw [Equiv.symm_apply_apply] at h
  exact sub_eq_zero.mp h

private def CellRowPasses (f : CellVars D R K → ℂ) : Prop :=
  let e := Fintype.equivFin (CellVars D R K)
  EntriesVanish (fun o : Coord [Fintype.card (CellVars D R K),1] => f (e.symm (o 0)))

private theorem CellRowPasses.at {f : CellVars D R K → ℂ} (pass : CellRowPasses (K := K) f)
    (j : CellVars D R K) : f j = 0 := by
  let e := Fintype.equivFin (CellVars D R K)
  have h := EntriesVanish.at pass (e j) (0 : Fin 1)
  change f (e.symm (e j)) = 0 at h
  rwa [Equiv.symm_apply_apply] at h

/-- Key geometry and the two fixed-part selections precede the stored vector check. -/
def KeyChecks (rd : KeyEvaluation) (re im : Option T.Slaved) : Prop :=
  let key := keyOf ((R.layouts K).layout a.1.1) a.2
  key ≠ .private_ ∧ IsKeyEvaluation a.1.1 key rd ∧
    PartBound T rd.label (keyWithMode rd.label.1 key) false re ∧
    PartBound T rd.label (keyWithMode rd.label.1 key) true im ∧
    VectorPasses W K a ((rd.sign : ℂ) • partVec re im rd.conj)

theorem key_of_checks {rd : KeyEvaluation} {re im : Option T.Slaved}
    (pass : KeyChecks W K a rd re im) : W.KeyRow K a rd re im :=
  ⟨pass.1,pass.2.1,pass.2.2.1,pass.2.2.2.1,pass.2.2.2.2.equal W K a⟩

def LeafChecks (conj : Bool) (source : CellVar D.mesh K (R.layouts K)) (re im : Option T.Slaved) : Prop :=
  (conj = false → source = a) ∧
  (conj = true → source.1.1 = -a.1.1 ∧ ConjugateGeometry ((R.layouts K).layout a.1.1)
    ((R.layouts K).layout source.1.1) ∧ ConjugateIndices ((R.layouts K).layout a.1.1)
    ((R.layouts K).layout source.1.1) a.2 source.2) ∧
  re.isSome = true ∧
  (∀ j, re = some j → T.evalCell j = some ⟨K,source⟩ ∧ T.evalImag j = false) ∧
  (∀ j, im = some j → T.evalCell j = some ⟨K,source⟩ ∧ T.evalImag j = true) ∧
  (im = none → a.1.1 = (0,0)) ∧
  VectorPasses W K a (partVec re im conj)

theorem leaf_of_checks {conj : Bool} {source : CellVar D.mesh K (R.layouts K)} {re im : Option T.Slaved}
    (pass : LeafChecks W K a conj source re im) : W.LeafRow K a conj source re im := by
  rcases pass with ⟨b,c,e,f,g,h,i⟩
  refine ⟨b,?_,e,f,g,h,i.equal W K a⟩
  intro hc
  obtain ⟨label,geometry,indices⟩ := c hc
  exact ⟨label,conjDatum_of_indices geometry indices⟩

/-- Test both sides of the form on the same unused coordinate. -/
def UnusedChecks : Prop :=
  VectorPasses W K a 0 ∧ CellRowPasses (K := K) (R.cellForm K (.inl (.inl a))) ∧
  CellRowPasses (K := K) (fun j => R.cellForm K j (.inl (.inl a))) ∧
  (∀ j e, (⟨R.creditOwner j e,R.creditCoord j e⟩ : Σ L : Fin D.mesh.count, CellVar D.mesh L (R.layouts L))
    ≠ ⟨K,a⟩)

theorem unused_of_checks (pass : UnusedChecks W K a) : W.UnusedRow K a :=
  ⟨pass.1.equal W K a,fun j => ⟨CellRowPasses.at K pass.2.1 j,CellRowPasses.at K pass.2.2.1 j⟩,
    pass.2.2.2⟩

private abbrev CellDatumAt := ((R.layouts K).layout a.1.1).Datum
private abbrev RelationAt := ((R.layouts K).layout a.1.1).RelIndex

private def relationSum (rel : RelationAt K a → CellDatumAt K a → ℂ)
    (rows : Finset (RelationAt K a)) (mult : RelationAt K a → ℂ) (d : CellDatumAt K a) : ℂ :=
  ∑ ρ ∈ rows, mult ρ * rel ρ d

private def relationTarget (coef : CellDatumAt K a → ℂ) : T.Slaved → ℂ := by
  classical
  exact -∑ d ∈ Finset.univ.filter (fun d => d ≠ a.2), coef d • W.rowVec K ⟨a.1,d⟩

private def CoefficientVanishes (f : ℂ) : Prop :=
  EntriesVanish (fun _ : Coord [1,1] => f)

private theorem CoefficientVanishes.zero {f : ℂ} (pass : CoefficientVanishes f) : f = 0 :=
  pass.at (0 : Fin 1) (0 : Fin 1)

/-- Derived rows compare the finite relation combination at the pivot, at every
pressure column, and at every unavailable source. -/
def DerivedChecks (rel : RelationAt K a → CellDatumAt K a → ℂ)
    (rows : Finset (RelationAt K a)) (mult : RelationAt K a → ℂ) : Prop :=
  let coef := relationSum K a rel rows mult
  CoefficientVanishes (coef a.2 - 1) ∧
  (∀ d, isPressureDatum ((R.layouts K).layout a.1.1) d = true → CoefficientVanishes (coef d)) ∧
  (∀ d, d ≠ a.2 → ¬ (W.rank K ⟨a.1,d⟩ < W.rank K a ∧ ¬ (W.reason K ⟨a.1,d⟩).IsUnused) →
    CoefficientVanishes (coef d)) ∧
  VectorPasses W K a (relationTarget W K a coef)

theorem derived_of_checks {rel : RelationAt K a → CellDatumAt K a → ℂ}
    {rows : Finset (RelationAt K a)} {mult : RelationAt K a → ℂ}
    (equal : ∀ ρ d, rel ρ d = ((R.layouts K).layout a.1.1).relationRow ρ d)
    (pass : DerivedChecks W K a rel rows mult) : W.DerivedRow K a rows mult := by
  classical
  have eq : rel = ((R.layouts K).layout a.1.1).relationRow := funext fun ρ => funext (equal ρ)
  subst rel
  refine ⟨sub_eq_zero.mp pass.1.zero,fun d hd => (pass.2.1 d hd).zero,?_,?_⟩
  · intro d hne hcoeff
    by_contra unavailable
    exact hcoeff (pass.2.2.1 d hne unavailable).zero
  · exact pass.2.2.2.equal W K a

end
end AlpogeBuckmaster.Translation.TreeRowConditions
