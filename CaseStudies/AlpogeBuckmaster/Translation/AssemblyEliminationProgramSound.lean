import Translation.AssemblyEliminationWeightProgram

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open AssemblyElimination
open TreeGauge (EntriesVanish)
open private gate gate_fin from Auxiliary.AssemblyEliminationChecks
open private hermitian_of_pass from Translation.AssemblyCellLayerResiduals
open scoped ComplexOrder
noncomputable section

private theorem positive_of_sign {a : Tensor (Vec n)} (pos : ∀ i, 0 < a (vecCoord i)) :
    Passes (positiveTable n) a := by
  intro xs _
  cases xs
  change allPositive [[n]] (.cons a .nil)
  refine ⟨fun o => ?_, trivial⟩
  have eq : vecCoord (o 0) = o := by
    funext j
    exact Fin.cases rfl (fun t => Fin.elim0 t) j
  exact eq ▸ pos (o 0)

private theorem weak_of_sign {a : Tensor (Vec n)} (pos : ∀ i, 0 ≤ a (vecCoord i)) :
    Passes (weakTable n) a := by
  intro xs pass
  cases xs with
  | cons ε tail =>
    cases tail
    let z : Coord [] := fun i => Fin.elim0 i
    let _ : Unique (Coord []) := ⟨⟨z⟩, fun x => funext fun i => Fin.elim0 i⟩
    have he : 0 < ε z := pass.1 z
    change allPositive [[n]] ((weakTable n).conclusion.residuals.eval (.cons a (.cons ε .nil)))
    refine ⟨fun o => ?_, trivial⟩
    change 0 < ∑ u : Coord [n], ∑ x : Coord [], (a u + ε x) * gate (o 0).val (u 0).val
    rw [sumVector]
    simp only [Fintype.sum_unique]
    let i : Fin n := o 0
    change 0 < ∑ j : Fin n, (a (vecCoord j) + ε z) * gate i.val j.val
    have hit (j : Fin n) : gate i.val j.val = if i = j then 1 else 0 := gate_fin i j
    simpa [hit, mul_ite] using add_pos_of_nonneg_of_pos (pos i) he

private theorem positive_of_posDef {a : Matrix (Fin n) (Fin n) ℂ} (h : a.PosDef) :
    Passes (positiveForm n) (matrixTable (Equiv.refl _) a) := by
  intro xs _
  cases xs with
  | cons u tail =>
    cases tail
    change allPositive [[]] ((CellRows.gramMargin n).eval (.cons (matrixTable (Equiv.refl _) a) (.cons u .nil)))
    refine ⟨fun o => ?_, trivial⟩
    let x : Fin n → ℂ := fun i => u (vecCoord i)
    have h0 := CellRows.gramMargin_eval (matrixTable (Equiv.refl _) a) u o
    change 0 < ((CellRows.gramMargin n).eval (.cons (matrixTable (Equiv.refl _) a) (.cons u .nil))).get .here o
    rw [h0]
    change 0 < (star x ⬝ᵥ a *ᵥ x).re + |1 - CellRows.vectorSquare x|
    by_cases hx : x = 0
    · simp [hx, CellRows.vectorSquare]
    · exact add_pos_of_pos_of_nonneg (Complex.lt_def.mp (h.dotProduct_mulVec_pos hx)).1 (abs_nonneg _)

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {K : Fin D.mesh.count}
variable {B : CellBlocks (CellVars D R K)}

/-- These tests concern the three computed forms that still need their
matrix and polynomial programs. The remaining fields come from the static
elimination certificate. -/
structure ComputedFormTests (t : EliminationTables K B) : Prop where
  residual : Passes (weakForm t.width)
    (matrixTable (Equiv.refl _) ((t.rangeᴴ * t.remainder * t.range).map fun a => (a.re : ℂ)))
  zeroError : ∀ (ι : D.mesh.band K) j u, EntriesVanish (zeroErrorTable t ι j u)
  dominanceAdjoint : EntriesVanish (fun o => matrixTable (Equiv.refl _) t.rowDominance o -
    TreeGauge.adjointValue (matrixTable (Equiv.refl _) t.rowDominance) o)
  dominance : Passes (weakForm B.rowCount) (matrixTable (Equiv.refl _) t.rowDominance)

theorem ComputedFormTests.checked {t : EliminationTables K B} (forms : ComputedFormTests t)
    (pd : B.rowWeight.PosDef) (slack : 0 ≤ B.bandSlack ∧ B.bandSlack < 1)
    (band : ∀ ι ∈ D.mesh.band K,
      (labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1) ∧
      ∀ j : Fin 12, if 9 ≤ j.val then 0 ≤ B.bandWeight ι j else 0 < B.bandWeight ι j) :
    t.Checked := by
  refine ⟨forms.residual, ?_, ?_, fun ι hi => (band ι hi).1, ?_, ?_, ?_, pd.isHermitian,
    positive_of_posDef pd, hermitian_of_pass t.rowDominance forms.dominanceAdjoint, forms.dominance⟩
  · intro ι hι
    apply positive_of_sign
    intro i
    have hi : ¬ 9 ≤ (gradSlot i).val := Nat.not_le.mpr i.isLt
    change 0 < B.bandWeight ι (gradSlot i)
    simpa only [ite_eq_right hi] using (band ι hι).2 (gradSlot i)
  · intro ι hι
    apply weak_of_sign
    intro i
    let j : Fin 12 := ⟨9 + i.val, by omega⟩
    have hi : 9 ≤ j.val := Nat.le_add_right _ _
    change 0 ≤ B.bandWeight ι j
    simpa only [ite_eq_left hi] using (band ι hι).2 j
  · exact weak_of_sign (fun _ => slack.1)
  · exact positive_of_sign (fun _ => sub_pos.mpr slack.2)
  · intro zero ι hi j u
    funext a b
    have pass := (forms.zeroError ⟨ι, hi⟩ j u).at a b
    simp only [zeroErrorTable, zero, zero_div, sub_zero, Complex.ofReal_one, one_mul] at pass
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
    exact pass

theorem CellPlan.eliminationChecks_of_static {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (D : CellLayerData k C e m) (p : CellPlan n) (v : p.Inputs P l.rowCount k) (order : ℕ)
    (factor inverse : ∀ K : Fin n, Values P (CMat (p.rows K) (p.rows K)))
    (w : (p.staticEliminationCertificate v shift.mesh order factor inverse).witness)
    (same : l.toLayout.mesh w.val = D.mesh) (order_eq : D.azimuthOrder = order)
    {T : TreeEntry (l.withCharges w.val D same) (l.decodeWithPins w.val D same)}
    (s : Seeds (l.withCharges w.val D same) (l.decodeWithPins w.val D same) T)
    {rangeWidth treeRows : Fin D.mesh.count → ℕ} {total treeWidth nulls : ℕ}
    (columns : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K))
    (tree : SignedTree.LeafLayout T treeRows total treeWidth nulls)
    (raw : SignedTree.LeafTables (l.decodeWithPins w.val D same) treeRows total treeWidth nulls)
    (energy : ∀ K, CellEnergyTables (l.withCharges w.val D same) K)
    (forms : ∀ K, ComputedFormTests (eliminationTable (p.axes l w.val D same)
      (v.blockTables l w.val D same) s columns tree raw energy K)) :
    EliminationChecks (p.axes l w.val D same) (v.blockTables l w.val D same) s columns tree raw energy := by
  have facts K := p.staticElimination_of_witness l D v order factor inverse w same order_eq K
  exact ⟨fun K => (facts K).1, fun K =>
    (forms K).checked (facts K).2.1 (facts K).2.2.1 (facts K).2.2.2⟩

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
