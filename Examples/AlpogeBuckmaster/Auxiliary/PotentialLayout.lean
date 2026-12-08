import Certificate.PotentialLayout
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.PotentialEntry

open NumericalCertificates
noncomputable section

def read (view : TensorMap [P] [Q]) (w : Tensor P) : Tensor Q :=
  (view.eval (.cons w .nil)).get .here

theorem read_pipe (v : TensorMap [P] [Q]) (u : TensorMap [Q] [R]) (w : Tensor P) :
    read (v.pipeMaps u) w = read u (read v w) := by
  simp only [read, TensorMap.pipeMaps_eval]
  cases v.eval (.cons w .nil) with
  | cons _ tail =>
    cases tail
    rfl

theorem positiveSlack_mem (w : Tensor P) (ε : Tensor R0) :
    (positiveSlack P).Mem w (.cons ε .nil) ↔ ∀ o, 0 < ε o := by
  change ((∀ o, 0 < ε o) ∧ True) ↔ _
  simp

attribute [local irreducible] Region.Mem

theorem onView_mem (view : TensorMap [P] [Q]) (r : Region Q [R0]) (w : Tensor P) (ε : Tensor R0) :
    (onView view r).Mem w (.cons ε .nil) ↔ r.Mem (read view w) (.cons ε .nil) := by
  unfold onView Region.Mem
  dsimp only
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change allPositive r.shapes (r.residuals.eval ((view.eval (.cons w .nil)).append (.cons ε .nil))) ↔
    allPositive r.shapes (r.residuals.eval (.cons (read view w) (.cons ε .nil)))
  unfold read
  cases view.eval (.cons w .nil) with
  | cons _ tail =>
    cases tail
    rfl

/-- A component selected by a finite list of intersections receives the
parent's exact candidate value and test. -/
theorem member_mem (rs : List (Region P [R0])) (tail : Region P [R0])
    (w : Tensor P) (x : Tuple Tensor [R0]) (h : (rs.foldr Region.inter tail).Mem w x)
    (r : Region P [R0]) (hr : r ∈ rs) : r.Mem w x := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    obtain ⟨ha, hs⟩ := (Region.inter_mem _ _ _ _).1 h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ha
    · exact ih hs hr

/-- Restrict the parent check to a component evaluated at the same slack. -/
def viewWitness (view : TensorMap [P] [Q]) (c : Certificate Q [R0]) (w : Tensor P)
    (premise : c.premise = positiveSlack Q)
    (pass : ∀ ε : Tensor R0, (∀ o, 0 < ε o) → (onView view c.conclusion).Mem w (.cons ε .nil)) :
    c.witness := by
  refine ⟨read view w, ?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs
  rw [premise, positiveSlack_mem] at hp
  exact (onView_mem _ _ _ _).mp (pass ε hp)

end
end AlpogeBuckmaster.Translation.PotentialEntry
