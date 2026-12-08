import Certificate.ScalarCertificate
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation
open NumericalCertificates
noncomputable section

def ScalarField.index (f : ScalarField) : Fin scalarWidth :=
  ⟨f.column, by cases f <;> decide⟩

def scalarValue (w : Tensor ScalarWitness) (f : ScalarField) := w (vecCoord f.index)

theorem readField_eval (p : Slot Γ ScalarWitness) (env : Tuple Tensor Γ) (f : ScalarField) (o : Coord []) :
    (readField p f).eval env o = scalarValue (env.get p) f := by
  change (∑ u : Coord [scalarWidth], env.get p u *
    ((if (u 0).val - (f.index.val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ)) = _
  rw [sumVector, Finset.sum_eq_single f.index]
  · simp [vecCoord,scalarValue]
  · intro j _ hj
    have ne : (j.val : ℤ) ≠ f.index.val := by exact_mod_cast (fun e => hj (Fin.ext e) : j.val ≠ f.index.val)
    simp [vecCoord,sub_eq_zero,ne]
  · simp

attribute [local irreducible] Region.Mem

private def test (ε : ℝ) : Tuple Tensor [R0] := .cons (fun _ => ε) .nil
private def origin : Coord [] := fun i => Fin.elim0 i

private theorem checked_member (ms : List (TensorMap Γ [R0])) (env : Tuple Tensor Γ)
    (h : allPositive (List.replicate ms.length []) ((collectScalars ms).eval env))
    (m : TensorMap Γ [R0]) (hm : m ∈ ms) : ∀ o, 0 < (m.eval env).get .here o := by
  induction ms with
  | nil => simp at hm
  | cons a ms ih =>
    change allPositive ([] :: List.replicate ms.length []) ((TensorMap.pairMaps a (collectScalars ms)).eval env) at h
    rw [TensorMap.pairMaps_eval] at h
    cases e : a.eval env with | cons v xs =>
    cases xs
    rw [e] at h
    rcases List.mem_cons.mp hm with eq | mem
    · subst m; rw [e]; exact h.1
    · exact ih h.2 mem

theorem scalar_check {ms : List (TensorMap [ScalarWitness,R0] [R0])} (w : (scalarChecksCertificate ms).witness) (m : TensorMap [ScalarWitness,R0] [R0])
    (hm : m ∈ ms) (ε : ℝ) (he : 0 < ε) :
    0 < (m.eval (.cons w.val (test ε))).get .here origin := by
  have hp : (scalarChecksCertificate ms).premise.Mem w.val (test ε) := by
    unfold Region.Mem
    exact ⟨fun _ => he,trivial⟩
  have h := w.property _ hp
  unfold Region.Mem at h
  exact checked_member ms (.cons w.val (test ε)) h m hm origin

theorem positive_of_scalar_witness (w : scalarCertificate.witness) (f : ScalarField) (hf : f ∈ positiveFields) :
    0 < scalarValue w.val f := by
  have h := scalar_check w (positiveField f)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf)))) 1 zero_lt_one
  change 0 < (readField .here f).eval (.cons w.val (test 1)) origin at h
  rw [readField_eval] at h
  exact h

theorem nonnegative_of_scalar_witness (w : scalarCertificate.witness) (f : ScalarField)
    (hf : f ∈ nonnegativeFields) : 0 ≤ scalarValue w.val f := by
  apply (nonnegative_iff_positive_slack _).2
  intro ε he
  have h := scalar_check w (nonnegativeField f)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hf)))) ε he
  let v := (readField .here f).eval (.cons w.val (test ε))
  have hv (u) : v u = scalarValue w.val f := readField_eval _ _ _ u
  change 0 < ∑ u : Coord [], ∑ _ : Coord [], (v u + ε) at h
  simpa [hv,Coord] using h

/-- Both one-sided residuals hold at every positive slack on the same scalar. -/
theorem fixed_of_checks_witness {ms : List (TensorMap [ScalarWitness, R0] [R0])}
    (w : (scalarChecksCertificate ms).witness) (f : ScalarField) (num den : ℕ)
    (hm : ∀ lower, fixedField f num den lower ∈ ms) :
    scalarValue w.val f = (num : ℝ) / den := by
  have nonneg (lower : Bool) :
      0 ≤ (if lower then scalarValue w.val f - (num : ℝ)/den else (num : ℝ)/den - scalarValue w.val f) := by
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have h := scalar_check w _ (hm lower) ε he
    let v := (readField .here f).eval (.cons w.val (test ε))
    have hv (u) : v u = scalarValue w.val f := readField_eval _ _ _ u
    cases lower
    · change 0 < ∑ u : Coord [], ∑ _ : Coord [], (((num : ℤ) : ℝ)/((den : ℤ) : ℝ) - v u + ε) at h
      simpa [hv,Coord] using h
    · change 0 < ∑ u : Coord [], ∑ _ : Coord [], (v u - ((num : ℤ) : ℝ)/((den : ℤ) : ℝ) + ε) at h
      simpa [hv,Coord] using h
  exact le_antisymm (sub_nonneg.mp (nonneg false)) (sub_nonneg.mp (nonneg true))

theorem fixed_of_scalar_witness (w : scalarCertificate.witness) (f : ScalarField) (num den : ℕ)
    (hf : (f,num,den) ∈ fixedFields) : scalarValue w.val f = (num : ℝ) / den := by
  apply fixed_of_checks_witness w f num den
  intro lower
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨(f,num,den),hf,?_⟩
  cases lower <;> simp

end
end AlpogeBuckmaster.Translation
