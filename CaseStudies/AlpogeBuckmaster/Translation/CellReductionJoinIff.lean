import Translation.CellReductionJoin

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates
open private selectRegion_mem zeroCoord from Translation.CellReductionJoin
open private selectRegion from Certificate.CellReductionJoin
noncomputable section

private theorem splitArgs {U : List TensorTy} (T : List TensorTy) (qs : Tuple Tensor (T ++ U)) :
    ∃ xs : Tuple Tensor T, ∃ ys : Tuple Tensor U, xs.append ys = qs := by
  induction T with
  | nil => exact ⟨.nil, qs, rfl⟩
  | cons t ts ih =>
    cases qs with
    | cons x rest =>
      obtain ⟨xs, ys, rfl⟩ := ih rest
      exact ⟨.cons x xs, ys, rfl⟩

/-- Characterize passing on a given parent. This lets a larger integration
reuse a checked prefix while regrouping independent query families. -/
theorem join_included_iff (v1 : TensorMap [P] [A]) (v2 : TensorMap [P] [B])
    (a : Certificate A T) (b : Certificate B U) (w : Tensor P) :
    IncludedAt w (join v1 v2 a b).premise (join v1 v2 a b).conclusion ↔
      IncludedAt (read v1 w) a.premise a.conclusion ∧ IncludedAt (read v2 w) b.premise b.conclusion := by
  constructor
  · intro checked
    exact ⟨(firstWitness v1 v2 a b ⟨w,checked⟩).property, (lastWitness v1 v2 a b ⟨w,checked⟩).property⟩
  · rintro ⟨ha,hb⟩ qs
    cases qs with
    | cons tag arguments =>
      obtain ⟨xs,ys,rfl⟩ := splitArgs T arguments
      have same : tag = (fun _ => tag zeroCoord) := by
        funext o
        exact congrArg tag (funext fun i => i.elim0)
      generalize h : tag zeroCoord = t at same
      rw [same]
      change (selectRegion ..).Mem w _ → (selectRegion ..).Mem w _
      rw [selectRegion_mem, selectRegion_mem]
      by_cases e : t = 0
      · simpa only [ite_eq_left e] using ha xs
      · simpa only [ite_eq_right e] using hb ys

end
end AlpogeBuckmaster.Translation.CellReduction
