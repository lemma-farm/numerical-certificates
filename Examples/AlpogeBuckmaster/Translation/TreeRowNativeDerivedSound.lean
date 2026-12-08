import Translation.TreeRowNativeDerived
import Translation.TreeRowNativeChecks
import Translation.TreeRowConditionsReasons

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellFormula (CellLayout)
open CellCalculusRecord (FiniteLayout)
open TreeCandidate.Program
open private CoefficientVanishes relationSum relationTarget from Translation.TreeRowConditionsReasons
noncomputable section

variable {n k : ℕ} {P Q : TensorTy} {shift : RowShift.Layout n}
  {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}
variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable {K : Fin D.mesh.count} (b : CellVar D.mesh K (R.layouts K))
private abbrev L := (R.layouts K).layout b.1.1

private theorem coefficientVanishes {z : ℂ} (h : z = 0) : CoefficientVanishes z := by
  subst z
  exact entriesVanish_zero 1 1

set_option maxHeartbeats 600000 in
/-- Replay a derived row using the exact relation, coefficient, and embedding addresses. -/
theorem DerivedMaps.derivedChecks_of_mem (a : DerivedMaps P r c p.slaved) (tree : Values P p.Data)
    (v : Tensor P) (W : RowEntry D R T)
    (rowOrder : (L b).RelIndex ≃ Fin r) (datumOrder : (L b).Datum ≃ Fin c)
    (slavedOrder : T.Slaved ≃ Fin p.slaved)
    (rel : (L b).RelIndex → (L b).Datum → ℂ) (rows : Finset (L b).RelIndex)
    (mult : (L b).RelIndex → ℂ)
    (selected : ∀ ρ, a.selected (rowOrder ρ) = true ↔ ρ ∈ rows)
    (weight : ∀ ρ, read a.weight v (vecCoord (rowOrder ρ)) = mult ρ)
    (relation : ∀ ρ d, read a.relation v (pairCoord (rowOrder ρ) (datumOrder d)) = rel ρ d)
    (source : ∀ d j, read a.rows v (pairCoord (datumOrder d) (slavedOrder j)) = W.rowVec K ⟨b.1,d⟩ j)
    (actual : ∀ j, read a.actual v (pairCoord (0 : Fin 1) (slavedOrder j)) = W.rowVec K b j)
    (pivot : a.pivot = datumOrder b.2)
    (zero : ∀ d, isPressureDatum (L b) d = true ∨
        (d ≠ b.2 ∧ ¬ (W.rank K ⟨b.1,d⟩ < W.rank K b ∧ ¬ (W.reason K ⟨b.1,d⟩).IsUnused)) →
      a.zero (datumOrder d) = true)
    (pass : ∀ r ∈ a.regions tree, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    TreeRowConditions.DerivedChecks W K b rel rows mult := by
  classical
  have h := a.of_mem tree v pass
  let coef := relationSum K b rel rows mult
  have checked (d : (L b).Datum) :
      read (a.coefficient tree) v (pairCoord (0 : Fin 1) (datumOrder d)) = coef d := by
    rw [a.coefficient_at, Finset.sum_filter, ← rowOrder.sum_comp]
    change (∑ ρ : (L b).RelIndex, if a.selected (rowOrder ρ) = true then
      read a.weight v (vecCoord (rowOrder ρ)) * read a.relation v (pairCoord (rowOrder ρ) (datumOrder d)) else 0) =
      coef d
    simp only [selected, weight, relation]
    have set : (Finset.univ.filter fun ρ => ρ ∈ rows) = rows := by ext ρ; simp
    rw [← Finset.sum_filter, set]
    rfl
  have zeroCoef (d : (L b).Datum) (test : a.zero (datumOrder d) = true) : CoefficientVanishes (coef d) :=
    coefficientVanishes ((checked d).symm.trans (h.2.1 _ test))
  refine ⟨?_, fun d hd => zeroCoef d (zero d (Or.inl hd)),
    fun d ne blocked => zeroCoef d (zero d (Or.inr ⟨ne,blocked⟩)), ?_⟩
  · have equal : coef b.2 = 1 := by rw [← checked, ← pivot]; exact h.1
    exact coefficientVanishes (sub_eq_zero.mpr equal)
  · apply vectorPasses_of_equal
    funext j
    have replay := h.2.2 (slavedOrder j)
    rw [actual j, Finset.sum_filter, ← datumOrder.sum_comp] at replay
    simp only [checked, source, pivot, datumOrder.injective.ne_iff] at replay
    unfold relationTarget
    simp only [Pi.neg_apply, Finset.sum_apply, Finset.sum_filter, ite_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    exact replay

end
end AlpogeBuckmaster.Translation.TreeRowNative
