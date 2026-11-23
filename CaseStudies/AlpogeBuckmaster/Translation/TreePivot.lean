import Auxiliary.TreePivot
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode Breakdown.CellCert.Finite
open Breakdown.CertCell.Certificate (PassesPivotCount)
noncomputable section

/-- The four pivot residuals on every test vector and positive slack. -/
def PivotChecks (a b cols : Nat) (root : Fin nodes)
    (p : Tensor (PivotFlags nodes (a+b))) (s : Tensor (Mat nodes (a+b)))
    (f : Tensor (Forms nodes (a+b))) : Prop :=
  ∀ (x : Fin (a+b) → ℝ) (ε : ℝ), 0 < ε →
    allPositive [[a+b],[nodes,a+b],[],[]] ((pivotCount nodes a b cols root).eval (pivotArgs p s f x ε))

private theorem checks_iff (root : Fin nodes) (p : Tensor (PivotFlags nodes (a+b)))
    (s : Tensor (Mat nodes (a+b))) (f : Tensor (Forms nodes (a+b))) :
    PivotChecks a b cols root p s f ↔
      (∀ i : Fin (a+b), ∃ ν : Fin nodes, p (pairCoord ν i) ≠ 0) ∧
      (∀ (ν : Fin nodes) (i : Fin (a+b)), p (pairCoord ν i) ≠ 0 → 0 < s (pairCoord ν i)) ∧
      (∀ x : Fin (a+b) → ℝ, 0 ≤ ∑ i, ∑ j, x i * f (formCoord root i j) * x j) ∧ cols ≤ b := by
  classical
  let o : Coord [] := fun j => Fin.elim0 j
  have allChecks (out : Tuple Tensor [Vec (a+b), Mat nodes (a+b), R0, R0]) :
      allPositive [[a+b],[nodes,a+b],[],[]] out ↔
        (∀ u, 0 < out.get .here u) ∧ (∀ u, 0 < out.get (.next .here) u) ∧
        (∀ u, 0 < out.get (.next (.next .here)) u) ∧
        (∀ u, 0 < out.get (.next (.next (.next .here))) u) := by
    cases out with | cons count out =>
    cases out with | cons slack out =>
    cases out with | cons front out =>
    cases out with | cons columns out =>
    cases out
    simp only [allPositive, Tuple.get, and_true]
  simp only [PivotChecks, allChecks]
  constructor
  · intro h
    have test := h (fun _ => 0) 1 zero_lt_one
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have count := test.1 (vecCoord i)
      rw [pivotCount_count] at count
      by_contra! missing
      simp [missing] at count
    · intro ν i hi
      have slack := test.2.1 (pairCoord ν i)
      rwa [pivotCount_slack, ite_eq_left hi] at slack
    · intro x
      apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      have front := (h x ε hε).2.2.1 o
      rwa [pivotCount_root] at front
    · have columns : 0 ≤ (b : ℝ) - (cols : ℝ) := by
        apply (nonnegative_iff_positive_slack _).2
        intro ε hε
        have count := (h (fun _ => 0) ε hε).2.2.2 o
        rwa [pivotCount_columns] at count
      exact_mod_cast sub_nonneg.mp columns
  · rintro ⟨covered, slack, front, columns⟩ x ε hε
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      let i : Fin (a+b) := u 0
      have hu : u = vecCoord i := by
        funext j
        exact Fin.cases rfl (fun j => Fin.elim0 j) j
      rw [hu, pivotCount_count]
      obtain ⟨ν,hν⟩ := covered i
      exact lt_of_lt_of_le (by simp [hν])
        (Finset.single_le_sum (fun μ _ => by split <;> norm_num) (Finset.mem_univ ν))
    · intro u
      let ν : Fin nodes := u 0
      let i : Fin (a+b) := u 1
      have hu : u = pairCoord ν i := by
        funext j
        exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) j
      rw [hu, pivotCount_slack]
      split_ifs with hi
      · exact slack _ _ hi
      · exact zero_lt_one
    · intro u
      rw [pivotCount_root]
      exact add_pos_of_nonneg_of_pos (front x) hε
    · intro u
      rw [pivotCount_columns]
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by exact_mod_cast columns)) hε

variable {A B : Type} [Fintype A] [Fintype B]

def decodeFront (node : N ≃ Fin nodes) (coord : I ≃ Fin width) (f : Tensor (Forms nodes width)) :
    N → Matrix I I ℝ :=
  fun ν i j => f (formCoord (node ν) (coord i) (coord j))

/-- Install the shared pivot, slack, and front tables in the paper tree. -/
def withPivotTables (T : Breakdown.CertCell.Certificate.SignedTree A B)
    (node : T.Node ≃ Fin nodes) (coord : A ⊕ B ≃ Fin (Fintype.card A + Fintype.card B))
    (p : Tensor (PivotFlags nodes (Fintype.card A + Fintype.card B)))
    (s : Tensor (Mat nodes (Fintype.card A + Fintype.card B)))
    (f : Tensor (Forms nodes (Fintype.card A + Fintype.card B))) :
    Breakdown.CertCell.Certificate.SignedTree A B :=
  { T with
    pivots := fun ν => Finset.univ.filter (fun i => p (pairCoord (node ν) (coord i)) ≠ 0)
    slack := fun ν i => s (pairCoord (node ν) (coord i))
    front := decodeFront node coord f }

/-- The finite pivot checks recover the paper's four pivot-count conditions on
the same tree, using its own root and column type. -/
theorem passesPivotCount_iff (T : Breakdown.CertCell.Certificate.SignedTree A B)
    (node : T.Node ≃ Fin nodes) (coord : A ⊕ B ≃ Fin (Fintype.card A + Fintype.card B))
    (p : Tensor (PivotFlags nodes (Fintype.card A + Fintype.card B)))
    (s : Tensor (Mat nodes (Fintype.card A + Fintype.card B)))
    (f : Tensor (Forms nodes (Fintype.card A + Fintype.card B))) :
    PivotChecks (Fintype.card A) (Fintype.card B) (@Fintype.card T.Column T.columnFintype)
      (node T.root) p s f ↔ PassesPivotCount (withPivotTables T node coord p s f) := by
  classical
  let U := withPivotTables T node coord p s f
  have flag (ν : T.Node) (i : A ⊕ B) : i ∈ U.pivots ν ↔ p (pairCoord (node ν) (coord i)) ≠ 0 := by
    simp [U, withPivotTables]
  have front (x : Fin (Fintype.card A + Fintype.card B) → ℝ) :
      (∑ i, ∑ j, x i * f (formCoord (node T.root) i j) * x j) =
        quadValue (U.front U.root) (x ∘ coord) := by
    simp only [quadValue, dotProduct, Matrix.mulVec, Function.comp_apply, Finset.mul_sum, ← mul_assoc,
      U, withPivotTables, decodeFront]
    conv_lhs => enter [2, i]; rw [← coord.sum_comp (fun j => x i * f (formCoord (node T.root) i j) * x j)]
    rw [← coord.sum_comp (fun i => ∑ j : A ⊕ B, x i * f (formCoord (node T.root) i (coord j)) * x (coord j))]
  rw [checks_iff]
  constructor
  · rintro ⟨covered, slack, nonneg, columns⟩
    refine ⟨?_, ?_, ?_, columns⟩
    · intro i
      obtain ⟨ν,hν⟩ := covered (coord i)
      exact ⟨node.symm ν, (flag _ _).2 (by simpa using hν)⟩
    · intro ν i hi
      exact slack (node ν) (coord i) ((flag ν i).1 hi)
    · intro x
      have h := nonneg (x ∘ coord.symm)
      rw [front] at h
      simpa only [Function.comp_def, Equiv.symm_apply_apply] using h
  · intro h
    refine ⟨?_, ?_, ?_, h.column_count⟩
    · intro i
      obtain ⟨ν,hν⟩ := h.every_variable_pivoted (coord.symm i)
      exact ⟨node ν, by simpa using (flag ν (coord.symm i)).1 hν⟩
    · intro ν i hi
      have hν := h.slack_positive (node.symm ν) (coord.symm i) ((flag _ _).2 (by simpa using hi))
      simpa [U, withPivotTables] using hν
    · intro x
      rw [front]
      exact h.root_front_nonneg _

open Breakdown.CertCell in
/-- A tree entry using these pivot and slack tables satisfies its pivot-count
obligation with the front decoded from the same block. -/
theorem treeEntry_passesPivotCount {D : CellLayerData k C nE nM}
    {R : CellCalculus.CellCalculusEntry D} (T : TreeEntry D R)
    (node : T.Node ≃ Fin nodes)
    (coord : T.Slaved ⊕ T.Free ≃ Fin (@Fintype.card T.Slaved T.slavedFintype + @Fintype.card T.Free T.freeFintype))
    (p : Tensor (PivotFlags nodes (@Fintype.card T.Slaved T.slavedFintype + @Fintype.card T.Free T.freeFintype)))
    (s : Tensor (Mat nodes (@Fintype.card T.Slaved T.slavedFintype + @Fintype.card T.Free T.freeFintype)))
    (f : Tensor (Forms nodes (@Fintype.card T.Slaved T.slavedFintype + @Fintype.card T.Free T.freeFintype)))
    (pivots : ∀ ν i, i ∈ T.pivots ν ↔ p (pairCoord (node ν) (coord i)) ≠ 0)
    (slack : ∀ ν i, T.slack ν i = s (pairCoord (node ν) (coord i)))
    (checks : PivotChecks (@Fintype.card T.Slaved T.slavedFintype) (@Fintype.card T.Free T.freeFintype)
      (@Fintype.card T.Column T.columnFintype) (node T.root) p s f) :
    letI := T.slavedFintype
    letI := T.freeFintype
    PassesPivotCount (T.tree (decodeFront node coord f)) := by
  classical
  let _ : Fintype T.Slaved := T.slavedFintype
  let _ : Fintype T.Free := T.freeFintype
  let U := T.tree (decodeFront node coord f)
  have hp : (fun ν => Finset.univ.filter (fun i => p (pairCoord (node ν) (coord i)) ≠ 0)) = T.pivots := by
    funext ν
    ext i
    simpa using (pivots ν i).symm
  have hs : (fun ν i => s (pairCoord (node ν) (coord i))) = T.slack :=
    funext fun ν => funext fun i => (slack ν i).symm
  have same : withPivotTables U node coord p s f = U := by
    dsimp only [withPivotTables, U, TreeEntry.tree]
    rw [hp, hs]
  have passed := (passesPivotCount_iff U node coord p s f).1 checks
  rwa [same] at passed

end
end AlpogeBuckmaster.Translation.SignedTree
