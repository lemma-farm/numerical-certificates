import Translation.TreeRowNative
import Translation.TreeRowConditionsConjugate
import Translation.TreeCandidateGaugeProgram

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Assembly CellCalculus
open CellCalculusRecord (FiniteLayout NativeVar)
open Breakdown.CellCert.CellFormula (CellLayout)
open TreeCandidate.Program
open TreeRowConditions (ConjugateIndices)
open private guard from Translation.TreeCandidateGaugeProgram
noncomputable section

variable {n k : ℕ} {P Q : TensorTy} {shift : RowShift.Layout n}
  {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

private abbrev layoutAt (K : Fin n) (a : NativeVar shift K) : CellLayout :=
  CellCalculusLayout.layout shift (fun _ => 0) K a.1.1

private def conjugateDecidable (L L' : CellLayout) (a : L.Datum) (b : L'.Datum) :
    Decidable (ConjugateIndices L L' a b) := by
  rcases a with a|a|a|a|a|a|a|a <;> rcases b with b|b|b|b|b|b|b|b <;>
    simp only [ConjugateIndices] <;> infer_instance

private def cellAddress (l : FiniteLayout Q shift k) (a : Σ K, NativeVar shift K) :
    Fin l.embeddingCount :=
  l.embeddingRow ⟨a.1,.inl (.inl a.2)⟩

private theorem cellAddress_injective (l : FiniteLayout Q shift k) :
    Function.Injective (cellAddress l) := by
  rintro ⟨K,a⟩ ⟨J,b⟩ h
  have same := l.embeddingRow.injective h
  have cells : K = J := congrArg Sigma.fst same
  subst J
  have parts := Sigma.mk.inj_iff.mp same
  have datum := Sum.inl.inj (Sum.inl.inj (eq_of_heq parts.2))
  cases datum
  rfl

private def evalMatches (p : TreeCandidate.Static.Plan l) (source : Σ K, NativeVar shift K)
    (imag : Bool) (j : Fin p.slaved) : Bool :=
  decide ((p.evalCell j).map (cellAddress l) = some (cellAddress l source)) &&
    decide (p.evalImag j = imag)

private def leafGuard (p : TreeCandidate.Static.Plan l) (K : Fin n)
    (target source : NativeVar shift K) (conj : Bool) (parts : Parts p.slaved) : Bool :=
  (if conj then
    decide (source.1.1 = -target.1.1) &&
      @decide _ (conjugateDecidable (layoutAt K target) (layoutAt K source) target.2 source.2)
   else decide (cellAddress l ⟨K,source⟩ = cellAddress l ⟨K,target⟩)) &&
  (parts.1.map (evalMatches p ⟨K,source⟩ false)).getD false &&
  (parts.2.map (evalMatches p ⟨K,source⟩ true)).getD (decide (target.1.1 = (0,0)))

/-- Check the exact source address, conjugation metadata and both slaved evaluations. -/
def leafRegion (p : TreeCandidate.Static.Plan l) (K : Fin n) (target source : NativeVar shift K)
    (conj : Bool) (parts : Parts p.slaved) : Region P (Tests p.width) :=
  guard (leafGuard p K target source conj parts)

private theorem evalMatches_of_true (p : TreeCandidate.Static.Plan l) (source : Σ K, NativeVar shift K)
    (imag : Bool) (j : Fin p.slaved) (h : evalMatches p source imag j = true) :
    p.evalCell j = some source ∧ p.evalImag j = imag := by
  simp only [evalMatches, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.2⟩
  cases eq : p.evalCell j with
  | none => simp [eq, Option.map] at h
  | some a =>
    have addr : cellAddress l a = cellAddress l source := by
      have checked := h.1
      rw [eq] at checked
      exact Option.some.inj checked
    exact congrArg some (cellAddress_injective l addr)

/-- Extract the discrete conclusions of the native leaf guard. -/
theorem leafMetadata_of_mem (p : TreeCandidate.Static.Plan l) (K : Fin n) (target source : NativeVar shift K)
    (conj : Bool) (parts : Parts p.slaved) (v : Tensor P)
    (h : (leafRegion (P := P) p K target source conj parts).Mem v (tests (fun _ => 0) 1)) :
    (conj = false → source = target) ∧
    (conj = true → source.1.1 = -target.1.1 ∧
      ConjugateIndices (layoutAt K target) (layoutAt K source) target.2 source.2) ∧
    parts.1.isSome = true ∧
    (∀ j, parts.1 = some j → p.evalCell j = some ⟨K,source⟩ ∧ p.evalImag j = false) ∧
    (∀ j, parts.2 = some j → p.evalCell j = some ⟨K,source⟩ ∧ p.evalImag j = true) ∧
    (parts.2 = none → target.1.1 = (0,0)) := by
  have passes : leafGuard p K target source conj parts = true := by
    unfold leafRegion at h
    generalize eq : leafGuard p K target source conj parts = flag at h ⊢
    cases flag
    · change (∀ _ : Coord [], (0 : ℝ) < 0) ∧ True at h
      exact (lt_irrefl 0 (h.1 (fun i => Fin.elim0 i))).elim
    · rfl
  simp only [leafGuard, Bool.and_eq_true] at passes
  obtain ⟨⟨same, real⟩, imag⟩ := passes
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    have both := of_decide_eq_true same
    have equality := cellAddress_injective l both
    exact eq_of_heq (Sigma.mk.inj_iff.mp equality).2
  · rintro rfl
    simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq] at same
    exact same
  · cases hp : parts.1 <;> simp [hp, Option.map, Option.getD] at real ⊢
  · intro j hj
    have verdict : evalMatches p ⟨K,source⟩ false j = true := by simpa [hj, Option.map, Option.getD] using real
    exact evalMatches_of_true p _ _ _ verdict
  · intro j hj
    have verdict : evalMatches p ⟨K,source⟩ true j = true := by simpa [hj, Option.map, Option.getD] using imag
    exact evalMatches_of_true p _ _ _ verdict
  · intro hp
    simpa [hp, Option.map, Option.getD] using imag

end
end AlpogeBuckmaster.Translation.TreeRowNative
