import Auxiliary.CreditPatch
import Auxiliary.CreditTestForm
import Translation.TreeLeaves

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode Matrix Breakdown.CertCell
open ComplexNode (CMat CVec)
noncomputable section

/-- Positivity of the credit margin on every complex trace datum and positive slack. -/
def DominanceChecks (B : Tensor (Mat tests tests)) (L : Tensor (Mat tests data))
    (credit : Tensor (CMat data data)) : Prop :=
  ∀ (g : Fin data → ℂ) (ε : ℝ), 0 < ε →
    0 < ((creditMargin tests data).eval
      (.cons B (.cons L (.cons credit (.cons (fun u => g (u 0)) (.cons (fun _ => ε) .nil)))))).get .here
      (fun a => Fin.elim0 a)

private theorem quadForm_sum (A : Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℂ) :
    Coupling.quadForm A g = ∑ i : Fin n, ∑ j : Fin n, (star (g i) * A i j * g j).re := by
  simp [Coupling.quadForm, dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum, mul_assoc]

/-- The finite trace and quadratic comparison imply the paper's `credit_le` field. -/
theorem credit_le_of_checks (P : Bridge.CreditPatch) (B : Tensor (Mat P.testCount P.testCount))
    (L : Tensor (Mat P.testCount P.dataCount)) (C : Tensor (CMat P.dataCount P.dataCount))
    (inverse : ∀ i j, B (pairCoord i j) = P.testForm⁻¹ i j)
    (trace : ∀ i d, L (pairCoord i d) = P.traceMap i d)
    (credit : ∀ i j, C (pairCoord i j) = P.credit i j)
    (checks : DominanceChecks B L C) :
    ∀ g : Fin P.dataCount → ℂ, Coupling.quadForm P.credit g ≤ Coupling.realQuadForm P.testForm⁻¹ (P.traceData g) := by
  intro g
  have traceAt (i : Fin P.testCount) : (∑ d : Fin P.dataCount, (L (pairCoord i d) : ℂ) * g d) = P.traceData g i := by
    simp [trace, Bridge.CreditPatch.traceData]
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε he
  have margin := checks g ε he
  rw [creditMargin_eval] at margin
  change 0 < Coupling.quadForm (P.testForm⁻¹.map fun a : ℝ => (a : ℂ)) (P.traceData g) -
    Coupling.quadForm P.credit g + ε
  rw [quadForm_sum, quadForm_sum]
  simpa only [traceAt, inverse, credit, Matrix.map_apply] using margin

def withAlgebraTables (P : Bridge.CreditPatch) (A : Tensor (Mat P.testCount P.testCount))
    (L : Tensor (Mat P.testCount P.dataCount)) (C : Tensor (CMat P.dataCount P.dataCount)) :
    Bridge.CreditPatch :=
  { P with
    testForm := decodeTestForm A
    traceMap := fun i j => L (pairCoord i j)
    credit := fun i j => C (pairCoord i j) }

/-- Decode the algebraic tables and certify the paper's positive-form and credit fields. -/
theorem algebra_of_checks (P : Bridge.CreditPatch) (A B : Tensor (Mat P.testCount P.testCount))
    (L : Tensor (Mat P.testCount P.dataCount)) (C : Tensor (CMat P.dataCount P.dataCount))
    (formChecks : TestFormChecks A B) (dominance : DominanceChecks B L C) :
    let Q := withAlgebraTables P A L C
    Q.testForm.PosDef ∧ ∀ g : Fin Q.dataCount → ℂ,
      Coupling.quadForm Q.credit g ≤ Coupling.realQuadForm Q.testForm⁻¹ (Q.traceData g) := by
  let Q := withAlgebraTables P A L C
  have inv : decodeTestForm B = Q.testForm⁻¹ := inverse_eq formChecks
  exact ⟨testForm_posDef formChecks,
    credit_le_of_checks Q B L C (fun i j => congrFun (congrFun inv i) j) (fun _ _ => rfl) (fun _ _ => rfl) dominance⟩

end
end AlpogeBuckmaster.Translation.CreditPatch

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode Breakdown.CertCell
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {T : TreeEntry D R} {rows : Fin D.mesh.count → Nat} {total width nulls : Nat}

/-- Certify the credit comparison on the very matrix read by the credit leaf. -/
theorem LeafTables.credit_le_of_checks (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (h : d.Matches e) (j : Fin R.creditCount) :
    let P := R.creditPatch j
    ∀ (B : Tensor (Mat P.testCount P.testCount)) (L : Tensor (Mat P.testCount P.dataCount)),
      (∀ i j, B (pairCoord i j) = P.testForm⁻¹ i j) → (∀ i r, L (pairCoord i r) = P.traceMap i r) →
      CreditPatch.DominanceChecks B L (d.credit j) →
      ∀ g : Fin P.dataCount → ℂ, Coupling.quadForm P.credit g ≤ Coupling.realQuadForm P.testForm⁻¹ (P.traceData g) := by
  intro P B L inverse trace checks
  exact CreditPatch.credit_le_of_checks P B L (d.credit j) inverse trace (h.credit j) checks

/-- Discharge the test-form and credit fields using the credit matrix already read by the tree. -/
theorem LeafTables.creditForms_of_checks (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (h : d.Matches e) (j : Fin R.creditCount) :
    let P := R.creditPatch j
    ∀ (A B : Tensor (Mat P.testCount P.testCount)) (L : Tensor (Mat P.testCount P.dataCount)),
      CreditPatch.decodeTestForm A = P.testForm → (∀ i r, L (pairCoord i r) = P.traceMap i r) →
      CreditPatch.TestFormChecks A B → CreditPatch.DominanceChecks B L (d.credit j) →
      P.testForm.PosDef ∧ ∀ g : Fin P.dataCount → ℂ,
        Coupling.quadForm P.credit g ≤ Coupling.realQuadForm P.testForm⁻¹ (P.traceData g) := by
  intro P A B L sameForm trace formChecks dominance
  have inv : CreditPatch.decodeTestForm B = P.testForm⁻¹ := by
    rw [CreditPatch.inverse_eq formChecks, sameForm]
  refine ⟨sameForm ▸ CreditPatch.testForm_posDef formChecks, ?_⟩
  exact d.credit_le_of_checks e h j B L (fun i j => congrFun (congrFun inv i) j) trace dominance

end
end AlpogeBuckmaster.Translation.SignedTree
