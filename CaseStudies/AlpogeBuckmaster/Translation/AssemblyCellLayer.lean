import Translation.AssemblyCellBlocks
import Translation.AssemblyActuatorModelData
import Translation.AssemblyRowConditions
import Translation.AssemblyBlindness

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks
open NumericalCertificates Breakdown.CertCell CellCalculus Assembly Matrix
open AssemblyBlindness AssemblyElimination
open TreeGauge (EntriesVanish productValue)
open Breakdown.CellCert.CellFormula (quadFormValue)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}

/-- The companion decoders supply these entries on the same cell calculus and tree. -/
structure Seeds (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (T : TreeEntry D R) where
  actuatorClosed : ∀ l, (D.actuatorValues l).IsConjugateClosed D.mesh.box
  coupling : CouplingEntries D R
  offModes : OffModeCover D
  exterior : ExteriorCover C nE nM
  farField : FarFieldValueSets
  rows : RowEntry D R T

def Seeds.actuatorModel (_s : Seeds D R T) : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space :=
  AssemblyRows.cellActuatorModel D

def decodeEntries (L : Axes D R) (w : Tables L) (s : Seeds D R T) : CellLayerEntries D R T where
  assembly := decodeAssembly L w s.actuatorModel
  coupling := s.coupling
  offModes := s.offModes
  exterior := s.exterior
  farField := s.farField
  rows := s.rows

abbrev Passes (c : Certificate P Q) (w : Tensor P) : Prop :=
  ∀ xs, c.premise.Mem w xs → c.conclusion.Mem w xs

variable {L : Axes D R} {w : Tables L} {s : Seeds D R T} {rank : Fin D.mesh.count → ℕ}

/-- All tests in this block use the same decoded row map and cell axes. -/
structure EntryChecks (L : Axes D R) (w : Tables L) (s : Seeds D R T)
    (F : AssemblyRows.WeightFactors (decodeEntries L w s).assembly rank) : Prop where
  rows : AssemblyRows.RowChecks (decodeEntries L w s).assembly (tailPolys L w s.actuatorModel) F
  tail : ∀ K (ι : D.mesh.resolved K),
    Passes (weakTable 5) (tailTable K ((decodeEntries L w s).assembly.blocks K) ι)
  gaugeBlind : ∀ K, EntriesVanish (productValue
    (rowMapTable (decodeEntries L w s).assembly K (L.var K)) (gaugeTable T K (L.var K)))
  headBlind : ∀ K, EntriesVanish (productValue
    (rowMapTable (decodeEntries L w s).assembly K (L.var K))
    (headTable D R K (L.var K) (Fintype.equivFin (D.mesh.resolved K))))
  pressureBlind : ∀ K,
    PressureChecks (decodeEntries L w s).assembly (decodeEntries L w s).coupling K
      (Fintype.equivFin (PressureDatum D R K)) (L.var K) (L.cell K).modes (bandFields L w K)

variable {F : AssemblyRows.WeightFactors (decodeEntries L w s).assembly rank}

theorem EntryChecks.row_conditions (check : EntryChecks L w s F)
    (inst : Instance.IsRowInstance D τ) : RowConditions D R (decodeEntries L w s).assembly :=
  AssemblyRows.rowConditions_of_checks inst (tailPolys_matches L w s.actuatorModel inst.values.mesh_valid) check.rows

theorem EntryChecks.tail_conditions (check : EntryChecks L w s F)
    (cell : CellCalculusConditions D R) : TailConditions D R (decodeEntries L w s).assembly := by
  exact tailConditions_of_checked _ cell (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun K ι => check.tail K ι) (fun _ => rfl) (fun _ => rfl)

theorem top_block (L : Axes D R) (w : Tables L) (s : Seeds D R T) :
    ∀ K (ι : D.mesh.resolved K) (x : CellVars D R K → ℂ),
      quadFormValue (((decodeEntries L w s).assembly.blocks K).topBlock ι.1) x = topValue D R K ι x :=
  fun K ι x => canonicalTopBlock_value K ι x

theorem EntryChecks.rows_gauge_blind (check : EntryChecks L w s F) :
    ∀ K c, ((decodeEntries L w s).assembly.blocks K).rowMap *ᵥ T.gaugeDir K c = 0 :=
  fun K => rows_gauge_blind_of_checks (L.var K) (check.gaugeBlind K)

theorem EntryChecks.rows_head_blind (check : EntryChecks L w s F) (cell : CellCalculusConditions D R) :
    ∀ K (ι : D.mesh.resolved K),
      ((decodeEntries L w s).assembly.blocks K).rowMap *ᵥ headUnit D R K ι.1 = 0 :=
  fun K => rows_head_blind_of_checks (L.var K) _ (cell.layouts_valid K) (check.headBlind K)

theorem EntryChecks.pressure_blind (check : EntryChecks L w s F)
    (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K))
    (hd : isPressureDatum ((R.layouts K).layout d.1.1) d.2 = true) :
    let B := (decodeEntries L w s).assembly.blocks K
    let P := (decodeEntries L w s).coupling.potential K
    (∀ j, B.potentialKept (Sum.inl (Sum.inl d)) j = 0 ∧
      B.potentialKept j (Sum.inl (Sum.inl d)) = 0 ∧
      B.pairingKept (Sum.inl (Sum.inl d)) j = 0 ∧ B.pairingKept j (Sum.inl (Sum.inl d)) = 0 ∧
      B.top (Sum.inl (Sum.inl d)) j = 0 ∧ B.top j (Sum.inl (Sum.inl d)) = 0 ∧
      P.portForm (Sum.inl (Sum.inl d)) j = 0 ∧ P.portForm j (Sum.inl (Sum.inl d)) = 0) ∧
    (∀ ι, B.topBlock ι (Sum.inl (Sum.inl d)) = 0 ∧
      ∀ j, B.topBlock ι j (Sum.inl (Sum.inl d)) = 0) ∧
    (∀ ι p j, B.potentialSource ι (Sum.inl (Sum.inl d)) p j = 0 ∧
      B.pairingSource ι (Sum.inl (Sum.inl d)) p j = 0 ∧ B.bandMap ι (Sum.inl (Sum.inl d)) p j = 0) :=
  (check.pressureBlind K).pressure_blind (bandFields_matches L w s.actuatorModel K _)
    (sources_outside L w s.actuatorModel K)
    (fun dp j => canonicalTop_pressure_zero K (budget L w K) dp.1 dp.2 j)
    (fun dp ι j => canonicalTopBlock_pressure_zero K ι dp.1 dp.2 j) d hd

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks
