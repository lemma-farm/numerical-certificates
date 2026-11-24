import Translation.AssemblyPotentialCharges
import Translation.AssemblyPotentialSource
import Translation.AssemblyPotentialWaves

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellFormula Assembly CellCalculus Matrix
open NumericalCertificates
open AssemblyRows (WeakMargins)
open AssemblyElimination (weakForm matrixTable matrix_nonneg)
noncomputable section
variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}
variable {A : AssemblyEntry D R} {P : CouplingEntries D R}
variable {S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop}

/-- The coupled cell and port residuals on the actual native variable axes. -/
structure GramTables (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) where
  kept : (K : Fin D.mesh.count) → Matrix (CellVars D R K) (CellVars D R K) ℂ
  port : (K : Fin D.mesh.count) → Matrix (CellVars D R K) (CellVars D R K) ℂ

def keptMargin (A : AssemblyEntry D R) (P : CouplingEntries D R) (K : Fin D.mesh.count)
    (x : CellVars D R K → ℂ) : ℝ :=
  (potentialExact D R K (P.potential K) x -
    highOwnAmount D K (P.potential K) (D.mesh.resolved K) (upperProfiles D R K (P.potential K) x)) -
      quadFormValue (A.blocks K).potentialKept x

def portMargin (P : CouplingEntries D R) (K : Fin D.mesh.count) (x : CellVars D R K → ℂ) : ℝ :=
  quadFormValue (P.potential K).portForm x -
    ∑ ι : D.mesh.resolved K, (couplingTailFull D R K (P.potential K) x ι true / (P.potential K).strainBalance ι.1
      + couplingTailFull D R K (P.potential K) x ι false / (P.potential K).velBalance ι.1)

/-- The moment replay ties the independent residual matrix tables to the cell
integrals. Gram checks separately certify their sign. -/
structure MomentReplay (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop) (T : GramTables D R) : Prop where
  kept : ∀ K x, S K x → quadFormValue (T.kept K) x = keptMargin A P K x
  port : ∀ K x, S K x → quadFormValue (T.port K) x = portMargin P K x

structure GramChecks (T : GramTables D R) : Prop where
  kept : ∀ K xs,
    let c := weakForm (Fintype.card (CellVars D R K))
    let v := matrixTable (Fintype.equivFin (CellVars D R K)) (T.kept K)
    c.premise.Mem v xs → c.conclusion.Mem v xs
  port : ∀ K xs,
    let c := weakForm (Fintype.card (CellVars D R K))
    let v := matrixTable (Fintype.equivFin (CellVars D R K)) (T.port K)
    c.premise.Mem v xs → c.conclusion.Mem v xs

theorem GramChecks.kept_sound {T : GramTables D R} (checks : GramChecks T)
    (replay : MomentReplay A P S T) (K : Fin D.mesh.count) (x : CellVars D R K → ℂ) (hx : S K x) :
    0 ≤ keptMargin A P K x := by
  rw [← replay.kept K x hx]
  exact matrix_nonneg (Fintype.equivFin _) (T.kept K) (checks.kept K) x

theorem GramChecks.port_sound {T : GramTables D R} (checks : GramChecks T)
    (replay : MomentReplay A P S T) (K : Fin D.mesh.count) (x : CellVars D R K → ℂ) (hx : S K x) :
    0 ≤ portMargin P K x := by
  rw [← replay.port K x hx]
  exact matrix_nonneg (Fintype.equivFin _) (T.port K) (checks.port K) x

/-- Fix both derived coupling fields from the shared model and group tables. -/
def canonical (D : CellLayerData k C nE nM) {R : CellCalculusEntry D}
    (P : CouplingEntries D R) : CouplingEntries D R :=
  {P with potential := fun K =>
    {P.potential K with
      couplingModel := couplingAt D K
      groupWave := waveEntry D K (P.potential K)} }

structure Canonical (P : CouplingEntries D R) : Prop where
  wave : ∀ K i, (P.potential K).groupWave i = waveEntry D K (P.potential K) i
  coupling : ∀ K α p, (P.potential K).couplingModel α p = couplingAt D K α p

theorem canonical_eq (P : CouplingEntries D R) : Canonical (canonical D P) := by
  constructor
  · intro K i
    simp only [canonical, waveEntry]
  · intro K α p
    rfl

private theorem zero_of_check {V : Type} [Fintype V] {f : V → ℂ}
    (h : WeakMargins (fun i => -‖f i‖ ^ 2)) (i : V) : f i = 0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp (h.nonneg i)) (sq_nonneg _)))

/-- Exact tests use the native components of the long-field coefficients.
The strain symmetry check ranges only over the finite stored harmonics. -/
structure ModelChecks (P : CouplingEntries D R) : Prop where
  longVel : ∀ K α, α ∉ (P.potential K).harmonicLabels → ∀ p ∈ (D.mesh.box K).rect,
    WeakMargins (fun a : Fin 3 => -‖labelVel D.azimuthOrder α (R.long K).velocity p a‖ ^ 2)
  longVort : ∀ K α, α ∉ (P.potential K).harmonicLabels → ∀ p ∈ (D.mesh.box K).rect,
    WeakMargins (fun a : Fin 3 => -‖labelVel D.azimuthOrder α (R.long K).vorticity p a‖ ^ 2)
  longStrain : ∀ K α, α ∉ (P.potential K).harmonicLabels → ∀ p ∈ (D.mesh.box K).rect,
    WeakMargins (fun ab : Fin 3 × Fin 3 => -‖labelGrad D.azimuthOrder α (R.long K).strain p ab‖ ^ 2)
  longGrad : ∀ K α, α ∉ (P.potential K).harmonicLabels → ∀ p ∈ (D.mesh.box K).rect,
    WeakMargins (fun ab : Fin 3 × Fin 3 => -‖labelGrad D.azimuthOrder α (R.long K).vorticityGrad p ab‖ ^ 2)
  symmetric : ∀ K (α : D.model.strain.labels K), ∀ p ∈ (D.mesh.box K).rect,
    WeakMargins (fun ab : Fin 3 × Fin 3 =>
      -‖D.model.strain.planeValue D.mesh.box K α.1 ab.1 ab.2 p -
        D.model.strain.planeValue D.mesh.box K α.1 ab.2 ab.1 p‖ ^ 2)

theorem ModelChecks.symmetry (h : ModelChecks P) (model : InstanceModel.ModelFacts D)
    (K : Fin D.mesh.count) (α : ℤ × ℤ) (a b : Fin 3) (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
    D.model.strain.planeValue D.mesh.box K α a b p = D.model.strain.planeValue D.mesh.box K α b a p := by
  by_cases hm : α ∈ D.model.strain.labels K
  · exact sub_eq_zero.mp (zero_of_check (h.symmetric K ⟨α, hm⟩ p hp) (a, b))
  · rw [model.strain_off_labels K α hm a b p, model.strain_off_labels K α hm b a p]

structure CoreChecks (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (creditLabel : Fin R.creditCount → ℤ × ℤ) : Prop where
  localBudgets : LocalChecks A P
  cover : CoverChecks A P creditLabel
  waves : WaveChecks P
  exterior : ExteriorChecks A P creditLabel
  region : RegionChecks D
  model : ModelChecks P
  source : SourceChecks A P
  stretch : ∀ K ι, ι ∉ D.mesh.resolved K →
    WeakMargins (fun _ : Fin 1 => (R.entryCharges K ι).stretchConst - Real.sqrt (7 / 2))

structure Checks (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (creditLabel : Fin R.creditCount → ℤ × ℤ) (T : GramTables D R) : Prop
    extends CoreChecks A P creditLabel where
  grams : GramChecks T

variable (A P S) in
/-- Assemble the checked local tests and the two quadratic margins on the
native row range. -/
theorem entryConditions_of_margins {creditLabel : Fin R.creditCount → ℤ × ℤ}
    {degree : Fin D.mesh.count → ℕ}
    (checked : CoreChecks A P creditLabel) (can : Canonical P) (model : InstanceModel.ModelFacts D)
    (kept : ∀ K x, S K x → 0 ≤ keptMargin A P K x)
    (port : ∀ K x, S K x → 0 ≤ portMargin P K x)
    (fields : ∀ K, AssemblyElimination.BandFields (CellVars D R K) (A.blocks K).rowCount (degree K))
    (fieldMatch : ∀ K, (fields K).Matches (B := A.blocks K) (D.mesh.box K) (D.mesh.band K))
    (credit : ∀ j, Bridge.IsCreditPatch (R.creditPatch j)) :
    PotentialEntryConditions D R A P S := by
  intro mesh cells harmonics state order charges regular hessian
  let loc := checked.localBudgets
  let cov := checked.cover
  have modelOff (K : Fin D.mesh.count) (α : ℤ × ℤ) (h : α ∉ (P.potential K).harmonicLabels) :
      α ∉ modelSupport D K := fun ha => h (cov.model_subset K ha)
  have modelAway (K : Fin D.mesh.count) (α : ℤ × ℤ) (h : α ∉ (P.potential K).harmonicLabels) :
      α ∉ D.model.velocity.labels K ∧ α ∉ D.model.vorticity.labels K ∧
        α ∉ D.model.strain.labels K ∧ α ∉ D.model.vorticityGrad.labels K := by
    have ht := modelOff K α h
    simpa only [modelSupport, Finset.mem_union, not_or, and_assoc] using ht
  exact
  { mesh_valid := mesh
    cell_conditions := cells
    kept_le := fun K x hx => sub_nonneg.mp (kept K x hx)
    port_dominates := fun K x hx => sub_nonneg.mp (port K x hx)
    balance_pos := fun K ι hi => loc.balance_pos K ⟨ι, hi⟩
    group_pos := loc.group_pos
    length_pos := loc.length_pos
    eps_length_pos := loc.eps_length_pos
    group_kappa := loc.group_kappa
    eps_nonneg := loc.eps_nonneg
    strain_cost := fun K ι hi => loc.cost_strain K ⟨ι, hi⟩
    vel_cost := fun K ι hi => loc.cost_vel K ⟨ι, hi⟩
    labels_iff := cov.labels_iff order
    source_eq := fun K ι hi x _ p j => checked.source.sound K ⟨ι, hi⟩ x p j
    source_bounded := source_bounded_of_fields fields fieldMatch
    high_ge := loc.high_ge
    young_pos := loc.young_pos
    band_charges := fun K ι hi p hp => loc.band_charges K ⟨ι, hi⟩ p hp
    leak_not_band := cov.leak_not_band
    partners_not_band := cov.partners_not_band
    partners_unresolved := cov.partners_unresolved
    group_link := fun K ι hi α ha hr hb => cov.group_link K ⟨ι, hi⟩ ha hr hb
    group_in_labels := fun K i β hb => cov.group_in_labels K i ⟨β, hb⟩
    group_disjoint := fun K i j β hi hj => cov.group_disjoint K i j ⟨β, hi⟩ hj
    model_harmonics := harmonics
    model_state := state
    azimuth_pos := order
    charges_regular := charges
    regular := regular
    hessian_symmetric := hessian
    eps_box := fun K ι hi => by
      obtain ⟨curl, strain, velocity⟩ := loc.eps_box K ⟨ι, hi⟩
      refine ⟨curl, ?_, ?_⟩
      · rw [mul_assoc]
        exact strain
      · rw [mul_div_assoc]
        exact velocity
    long_ge := loc.long_ge
    long_cut := loc.long_cut
    long_pos := loc.long_pos
    model_off_labels := fun K α h p hp => by
      rw [can.coupling K α p]
      have away := modelAway K α h
      exact couplingAt_zero K α p ((mesh.box_valid K).z_order.1.trans hp.2.1)
        (fun a b => model.strain_off_labels K α away.2.2.1 a b p)
        (fun a b => model.vorticityGrad_off_labels K α away.2.2.2 a b p)
    strain_off_labels := fun K α h p _ a b => model.strain_off_labels K α h a b p
    vorticity_grad_off_labels := fun K α h p _ a b => model.vorticityGrad_off_labels K α h a b p
    velocity_off_labels := fun K α h p _ a => model.velocity_off_labels K α h a p
    vorticity_off_labels := fun K α h p _ a => model.vorticity_off_labels K α h a p
    allowance_nonneg := fun K ι hi => loc.allowance_nonneg K ⟨ι, hi⟩
    curl_cost := fun K ι hi => loc.cost_curl K ⟨ι, hi⟩
    leak_unresolved := fun K ι hi => cov.leak_unresolved K ⟨ι, hi⟩
    charges_all := checked.region.sound
    stretch_const := fun K ι hi => sub_nonneg.mp ((checked.stretch K ι hi).nonneg 0)
    projection_block := cov.projection_block
    coupling_model := fun K α p hp u v => by
      rw [can.coupling K α p, couplingAt_on_cell K α p ((mesh.box_valid K).z_order.1.trans hp.2.1)]
      exact couplingMatrix_eval _ _ u v
    eps_ge := loc.eps_ge
    group_wave := fun K i => by
      rw [can.wave K i]
      exact ⟨checked.waves.valid loc order K i, rfl, rfl, rfl, rfl, rfl, rfl,
        checked.waves.harmonics K i, fun _ _ _ _ => rfl, fun _ _ a b => curlGradLift_eval _ a b,
        checked.waves.trace_zero K i⟩
    credit_patches := credit
    credit_lattice := cov.credit_lattice
    credit_label_ne := cov.credit_label_ne
    credit_deactivated := fun j K => cov.credit_deactivated K j
    model_labels_in := fun K α h p _ =>
      ⟨fun a => model.velocity_off_labels K α (modelAway K α h).1 a p,
        fun a => model.vorticity_off_labels K α (modelAway K α h).2.1 a p⟩
    long_labels_in := fun K α h p hp =>
      ⟨zero_of_check (checked.model.longVel K α h p hp), zero_of_check (checked.model.longVort K α h p hp),
        fun a b => zero_of_check (checked.model.longStrain K α h p hp) (a, b),
        fun a b => zero_of_check (checked.model.longGrad K α h p hp) (a, b)⟩
    model_strain_symmetric := checked.model.symmetry model
    groups_cover := fun K ι hi => cov.groups_cover K ⟨ι, hi⟩
    charges_cover := checked.exterior.sound cov order }

variable (A P S) in
theorem entryConditions_of_checks {creditLabel : Fin R.creditCount → ℤ × ℤ}
    {T : GramTables D R} {degree : Fin D.mesh.count → ℕ}
    (checked : Checks A P creditLabel T) (can : Canonical P) (model : InstanceModel.ModelFacts D)
    (replay : MomentReplay A P S T)
    (fields : ∀ K, AssemblyElimination.BandFields (CellVars D R K) (A.blocks K).rowCount (degree K))
    (fieldMatch : ∀ K, (fields K).Matches (B := A.blocks K) (D.mesh.box K) (D.mesh.band K))
    (credit : ∀ j, Bridge.IsCreditPatch (R.creditPatch j)) :
    PotentialEntryConditions D R A P S :=
  entryConditions_of_margins A P S checked.toCoreChecks can model
    (checked.grams.kept_sound replay) (checked.grams.port_sound replay) fields fieldMatch credit

end
end AlpogeBuckmaster.Translation.AssemblyPotential
