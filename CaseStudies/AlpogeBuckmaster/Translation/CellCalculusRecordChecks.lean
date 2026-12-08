import Translation.CellCalculusRecord
import Translation.CellLeafValues
import Translation.CellBoxReplayLeaf
import Translation.AssemblyPotentialRegion
import Translation.CellModelSplit

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellAnalysis
open MeasureTheory
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

private theorem meshAt {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    let i := K.cast (congrArg CellMesh.count same).symm
    M.box i = N.box K ∧ M.resolved i = N.resolved K := by
  subst M
  exact ⟨rfl,rfl⟩

private theorem modeLayoutsAt {M N : CellMesh} (same : M = N)
    (layouts : Fin M.count → CellModeLayouts) (m : ℕ) (K : Fin N.count)
    (check : ∀ i, IsCellModeLayouts m M i (layouts i)) :
    IsCellModeLayouts m N K (layouts (K.cast (congrArg CellMesh.count same).symm)) := by
  subst M
  exact check K

/-- The box test reads the same balancing length as the decoded mode charges. -/
theorem FiniteLayout.length_eq (l : FiniteLayout P s k) (w : Tensor P)
    (K : Fin n) (ι : CellBoxReplay.Resolved s.mesh K) (p : ℝ × ℝ) :
    ((l.box.length K ι).eval (.cons w (ModeCover.scalarArgs [p.1,p.2]))) =
      ModeCover.scalarArgs [((l.charges w).modeCharges K ((l.toLayout.mesh w).box K)).length ι p] := by
  let B := (l.toLayout.mesh w).box K
  exact EntryChargeData.fieldOnInput_eval _ 3 (l.chargeCorners K) (l.toLayout.endpoints K)
    w (project (l.chargeCorners K) w) B.r₁ B.r₂ B.z₁ B.z₂ p
    (projection_tuple _ _) (l.toLayout.endpoints_eq w K)

private theorem box_mesh (l : FiniteLayout P s k) (w : Tensor P) :
    CellMesh.decodeMesh s.mesh (l.box.wallsAt w) = l.toLayout.mesh w := by
  change CellMesh.decodeMesh s.mesh (project l.toLayout.walls w) = _
  rw [l.toLayout.walls_eq]
  rfl

/-- All pointwise checks concern the final decoded quantities. Box penalties,
lengths and walls are generated from the same tensor maps as the entry. -/
structure EntryChecks (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) : Prop where
  leaf :
    let Q := l.withCharges w D same
    ∀ K, ∀ q ∈ Q.cert.params, CellLeaf.Checks l.leaf w (K.cast (congrArg CellMesh.count same).symm)
      (Q.mesh.box K) (fun ι p => ModeCoefficients.ofPieces (Q.pieces q) (Q.cert.period q)
        (Q.bounds q) Q.cert.weightFn Q.azimuthOrder ι p) (Q.charges (some K))
  box : ∀ qs, (CellBoxReplay.certificate l.box l.penalties).premise.Mem w qs →
    (CellBoxReplay.certificate l.box l.penalties).conclusion.Mem w qs
  error_eq : ∀ i, (l.modelErrors i).eval (.cons w .nil) =
    .cons (CellBoxReplay.errorVector (D.modelErrors (i.cast (congrArg CellMesh.count same)))) .nil
  model_facts : InstanceModel.ModelFacts (l.withCharges w D same)
  model_signs : ∀ K, CellModelSplit.ErrorSigns (D.modelErrors K)
  model : CellModelSplit.Checks (l.withCharges w D same)

structure Checks (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) : Prop
    extends EntryChecks l w D same where
  charge : AssemblyPotential.RegionChecks (l.withCharges w D same)

/-- The resolved-mode projection suffices for cell calculus. The all-label
region tests are used separately by the later assembly. -/
abbrev ResolvedCharges (D : CellLayerData k C nE nM) : Prop :=
  ∀ K, IsChargeBound D.azimuthOrder (D.mesh.box K) (D.mesh.resolved K)
    D.given D.givenHess (D.charges (some K))

/-- Assemble the eleven paper conditions on the decoded record. The period
fact is the previously checked model certificate on the same data. -/
theorem FiniteLayout.conditions_of_resolved_checks (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (order : D.azimuthOrder = s.rows.azimuthOrder)
    (geometry : CellCalculusLayout.Geometry s (l.toLayout.rowData w))
    (params : CellCalculusLayout.ParamReplay s (l.toLayout.rowData w) (l.toLayout.plan w) w)
    (checks : EntryChecks l w D same)
    (charge : ResolvedCharges (l.withCharges w D same))
    (period : ∀ K, IsPeriodModel D.cert.params D.cert.period D.model.periodInverse
      (D.modelErrors K).periodInverse) :
    CellCalculusConditions (l.withCharges w D same) (l.decode w D same) := by
  let Q := l.withCharges w D same
  let M := l.toLayout.mesh w
  let F := l.fields w D same
  let count := congrArg CellMesh.count same
  let loc (K : Fin Q.mesh.count) : Fin n := K.cast count.symm
  let glob (i : Fin n) : Fin Q.mesh.count := i.cast count
  have comp (K : Fin Q.mesh.count) : glob (loc K) = K := Fin.ext rfl
  have facts := CellCalculusLayout.conditions_of_replay s (l.toLayout.rowData w)
    (l.toLayout.plan w) geometry w params
  have links (K : Fin Q.mesh.count) := F.toPaper_at Q same K
  have geom (K : Fin Q.mesh.count) := meshAt (N := Q.mesh) same K
  have covered (K : Fin Q.mesh.count) (ι : ℤ × ℤ) (h : ι ∈ Q.mesh.resolved K) :
      ι ∈ (CellCalculusLayout.mesh s (l.toLayout.rowData w)).resolved (loc K) :=
    Eq.mp (congrArg (fun labels : Finset (ℤ × ℤ) => ι ∈ labels) (geom K).2.symm) h
  have model := CellModelSplit.of_checks Q (fun K => l.longCut (loc K))
    checks.model_facts checks.model_signs checks.model
  have boxH : CellBoxReplay.BoxReplayConditions l.box l.penalties w
      (fun i => Q.modelErrors (glob i)) (fun i => (l.charges w).modeCharges i (M.box i))
      (CellLeaf.decode l.leaf w) := by
    refine ⟨checks.box,checks.error_eq,?_,?_⟩
    · exact CellBoxReplay.leafMaps_eval l.leaf w
    · intro i ι p _
      exact l.length_eq w i ι p
  change CellCalculusConditions Q (F.toPaper Q same)
  refine ⟨?_,?_,?_,charge,?_,?_,period,?_,?_,?_,?_⟩
  · intro K a ι mem
    rw [← (geom K).1] at a
    rw [← (geom K).2] at mem
    exact facts.axis_modes (loc K) a ι mem
  · intro K
    rw [(links K).1]
    change IsCellModeLayouts D.azimuthOrder Q.mesh K (l.toLayout.layouts w (loc K))
    rw [order]
    exact modeLayoutsAt same (l.toLayout.layouts w) _ K facts.layouts_valid
  · intro K q mem
    rw [(links K).2.1, ← (geom K).2]
    exact (checks.leaf K q mem).sound
  · intro K
    rw [(links K).2.2.1, (links K).2.1]
    have h := boxH.sound_on_mesh Q.azimuthOrder (same.symm.trans (box_mesh l w).symm) K
    rw [show Q.modelErrors (glob (loc K)) = Q.modelErrors K from congrArg Q.modelErrors (comp K)] at h
    have q : Q.charges (some K) = (l.charges w).modeCharges (loc K) (M.box (loc K)) := by
      change (l.charges w).modeCharges (loc K) (Q.mesh.box K) = _
      exact congrArg ((l.charges w).modeCharges (loc K)) (geom K).1.symm
    rw [q]
    exact h
  · intro K
    rw [(links K).2.2.2.1, (links K).2.2.2.2.1]
    exact model K
  · intro K g ι
    rw [(links K).2.2.2.2.2]
    let A := l.profiles w Q same
    have reg (a b : Fin 3) := A.regular K g ι a b
    change (∀ a b, AEStronglyMeasurable (fun p => A.decode (glob (loc K)) g ι p a b)
      (volume.restrict (Q.mesh.box K).rect)) ∧
      ∃ c : ℝ, ∀ p ∈ (Q.mesh.box K).rect, ∀ a b, ‖A.decode (glob (loc K)) g ι p a b‖ ≤ c
    rw [comp K]
    choose bound hb using fun a b => (reg a b).2
    refine ⟨fun a b => (reg a b).1, ∑ a : Fin 3, ∑ b : Fin 3, |bound a b|, ?_⟩
    intro p hp a b
    calc
      ‖A.decode K g ι p a b‖ ≤ bound a b := hb a b p hp
      _ ≤ |bound a b| := le_abs_self _
      _ ≤ ∑ j : Fin 3, |bound a j| := by
        exact Finset.single_le_sum (f := fun j => |bound a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |bound i j| := by
        exact Finset.single_le_sum (f := fun i : Fin 3 => ∑ j : Fin 3, |bound i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  · intro K ι mem
    rw [(links K).1]
    exact facts.pressure_placed (loc K) ι (covered K ι mem)
  · intro K ι mem
    rw [(links K).1]
    exact facts.gauge_placed (loc K) ι (covered K ι mem)
  · intro K ι mem neg
    rw [(links K).1]
    exact facts.plane_matched (loc K) ι (covered K ι mem) (covered K (labelFlip ι) neg)

theorem FiniteLayout.conditions_of_checks (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (order : D.azimuthOrder = s.rows.azimuthOrder)
    (geometry : CellCalculusLayout.Geometry s (l.toLayout.rowData w))
    (params : CellCalculusLayout.ParamReplay s (l.toLayout.rowData w) (l.toLayout.plan w) w)
    (checks : Checks l w D same)
    (period : ∀ K, IsPeriodModel D.cert.params D.cert.period D.model.periodInverse
      (D.modelErrors K).periodInverse) :
    CellCalculusConditions (l.withCharges w D same) (l.decode w D same) :=
  l.conditions_of_resolved_checks w D same order geometry params checks.toEntryChecks
    checks.charge.cellSound period

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
