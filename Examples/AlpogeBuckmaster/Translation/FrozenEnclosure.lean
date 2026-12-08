import Auxiliary.FrozenEnclosureBudget
import Auxiliary.FrozenEnclosureSamples
import Auxiliary.FrozenEnclosureStrain
import Translation.ShiftNumbers
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.FrozenEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell CertReduction MeasureTheory
open ShiftEnclosure (Space3 packedEntry displacement gradientBudget_of_packed_checks)
open private knot_fits from Auxiliary.ShiftMesh

noncomputable section

attribute [local irreducible] Region.Mem evaluated pointwise budget
  ShiftEnclosure.referenceAt

private def origin : Coord [] := fun i => Fin.elim0 i

private theorem witness_rows (s : ShiftEnclosure.Layout) (w : (certificate s).witness)
    (ε σ : ℝ) (y seed : Space3) (he : 0 < ε) :
    allPositive [[], [], [s.shells+2], [], []] ((budget s).eval (.cons w.val (inputs ε σ y seed))) ∧
      allPositive [[], []] ((pipeMaps (evaluated s) (pointwise s)).eval (.cons w.val (inputs ε σ y seed))) := by
  have premise : (certificate s).premise.Mem w.val (inputs ε σ y seed) := by
    unfold Region.Mem
    change (∀ _ : Coord [], 0 < ε) ∧ True
    exact ⟨fun _ => he, trivial⟩
  have pass := w.property (inputs ε σ y seed) premise
  simp only [certificate, Region.inter_mem] at pass
  unfold Region.Mem at pass
  exact pass

attribute [local irreducible] allPositive TensorMap.eval Step.eval

private theorem prefix_scalar (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) (f : ScalarField) :
    packedEntry (shiftPrefix s w) 0 f.column = packedEntry w 0 f.column := by
  apply prefix_entry
  have h : f.column < scalarWidth := f.index.isLt
  have hw : scalarWidth ≤ shiftWidth s := by
    change 31 ≤ 31 + _ + _ + _ + _ + 1 + _ + _ + _ + _
    omega
  simpa using h.trans_le hw

/-- The directional and cubic secant clauses concern the same model field and
the same finite witness. The original shift checks establish the geometry of
the shared step and knots. -/
theorem frozenFormBounded_of_witness (s : ShiftEnclosure.Layout) (w : (certificate s).witness)
    (shiftPass : ∀ x, (ShiftEnclosure.certificate s).premise.Mem (shiftPrefix s w.val) x →
      (ShiftEnclosure.certificate s).conclusion.Mem (shiftPrefix s w.val) x)
    (d : ExtendedCertificateData s.chart.parameters)
    (model : ∀ q ∈ d.params, d.model q = ShiftEnclosure.referenceAt s (shiftPrefix s w.val))
    (weight : d.weight = packedEntry (shiftPrefix s w.val) 0 ScalarField.weight.column)
    (target : d.modelFormBound = packedEntry (shiftPrefix s w.val) 0 ScalarField.modelFormBound.column) :
    FrozenFormBounded d (decodeNumbers s w.val) := by
  let v := shiftPrefix s w.val
  let step := packedEntry v 0 (ShiftEnclosure.offStep s)
  let r := decodeNumbers s w.val
  obtain ⟨hs, h0, hgaps, _, _⟩ := ShiftEnclosure.mesh_geometry s v
    (ShiftEnclosure.mesh_of_witness s v shiftPass)
  have budget_inputs (ε : ℝ) : inputs ε 0 0 0 = budgetInputs ε := rfl
  have budget_pass (ε : ℝ) (he : 0 < ε) :
      allPositive [[], [], [s.shells+2], [], []] ((budget s).eval (.cons w.val (budgetInputs ε))) := by
    rw [← budget_inputs ε]
    exact (witness_rows s w ε 0 0 0 he).1
  obtain ⟨strain, cubic, heights, mass, sum⟩ := budgetChecks s w.val budget_pass
  have knots (i : ℕ) (hi : i ≤ s.shells+1) :
      packedEntry v (ShiftEnclosure.offKnot s) i = packedEntry w.val (ShiftEnclosure.offKnot s) i := by
    apply prefix_entry
    apply lt_of_lt_of_le _ (knot_fits s)
    omega
  have h0' : packedEntry w.val (ShiftEnclosure.offKnot s) 0 = 0 :=
    (knots 0 (by omega)).symm.trans h0
  have gaps (i : ℕ) (hi : i < s.shells+1) :
      packedEntry w.val (ShiftEnclosure.offKnot s) i <
        packedEntry w.val (ShiftEnclosure.offKnot s) (i+1) := by
    rw [← knots i (by omega), ← knots (i+1) (by omega)]
    exact hgaps i hi
  have rows (σ : ℝ) (y seed : Space3) (ε : ℝ) (he : 0 < ε) :
      let f := ShiftEnclosure.referenceAt s v σ
      let h := displacement step seed
      0 < packedEnvelope s w.val ‖y‖ * ‖h‖ - ‖f (y+h)-f y‖ + ε ∧
        0 < inner ℝ (f (y+h)-f y) h + r.strainLower * ‖h‖^2 + ε := by
    exact sample_margins s w.val ε σ y seed (witness_rows s w ε σ y seed he).2
  refine ⟨strain, cubic, ?_, ?_, ?_⟩
  · intro q hq σ y u
    rw [model q hq]
    apply strain_lower_of_displacement (step := step) _ _ hs strain _ u
    intro seed
    apply (nonnegative_iff_positive_slack _).2
    exact fun ε he => (rows σ y seed ε he).2
  · intro q hq σ
    rw [model q hq]
    have fit : ShiftEnclosure.offKnot s + (s.shells+2) ≤ (Data s).shape.head! := by
      apply (knot_fits s).trans
      change shiftWidth s ≤ shiftWidth s + 2 + (s.shells + 2)
      omega
    apply gradientBudget_of_packed_checks s.shells 3 (by decide)
      (.here : Slot [Data s] (Data s)) (.cons w.val .nil)
      (ShiftEnclosure.offKnot s) (heightOffset s) fit le_rfl _ (step := step) hs origin
      h0' gaps heights
    · exact fun y seed ε he => (rows σ y seed ε he).1
    · exact (nonnegative_iff_positive_slack _).1 (sub_nonneg.mpr mass)
  · rw [weight, target, prefix_scalar s w.val .weight, prefix_scalar s w.val .modelFormBound]
    exact sum

/-- The shift decoder already installs the reference as the paper's given
field. The box-uniform model identity then identifies the frozen model. -/
theorem frozenFormBounded_of_shiftData (s : ShiftEnclosure.Layout) (w : (certificate s).witness)
    (shiftPass : ∀ x, (ShiftEnclosure.certificate s).premise.Mem (shiftPrefix s w.val) x →
      (ShiftEnclosure.certificate s).conclusion.Mem (shiftPrefix s w.val) x)
    (D : CellLayerData s.chart.parameters C nE nM)
    (uniform : IsBoxUniform (ShiftEnclosure.withShiftData s (shiftPrefix s w.val) D))
    (target : D.cert.modelFormBound = packedEntry (shiftPrefix s w.val) 0 ScalarField.modelFormBound.column) :
    FrozenFormBounded (ShiftEnclosure.withShiftData s (shiftPrefix s w.val) D).cert
      (decodeNumbers s w.val) :=
  frozenFormBounded_of_witness s w shiftPass _ uniform.model_eq rfl target

end
end AlpogeBuckmaster.Translation.FrozenEnclosure
