import Certificate.AssemblyGammaNativeCertificate
import Auxiliary.TreeGaugeKernel
import Auxiliary.CellMesh
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.AssemblyGamma.NativeCertificate
open NumericalCertificates RealNode ComplexNode

open TreeCandidate.Program (read readTuple)
open private member_of_fold from Auxiliary.CellMesh

set_option allowUnsafeReducibility true in
attribute [local reducible] AssemblyElimination.weakForm AssemblyElimination.weakTable

set_option maxHeartbeats 1000000
set_option maxRecDepth 1800

variable {P A : TensorTy} {width n nrows cols : ℕ}
private abbrev Passes (c : Certificate P qs) (w : Tensor P) :=
  ∀ xs, c.premise.Mem w xs → c.conclusion.Mem w xs

theorem prefix_eval (x : Tensor (CVec width)) (o : Coord [n]) (h : n ≤ width) :
    ((vectorPrefix width n).eval (.cons x .nil)).get .here o = x (vecCoord (Fin.castLE h (o 0))) := by
  let i : Fin width := Fin.castLE h (o 0)
  change (∑ u : Coord [width], (((if ((o 0).val : ℤ) - (u 0).val = 0 then 1 else 0 : ℤ) : ℝ) : ℂ) *
    x u) = x (vecCoord i)
  rw [sumVector, Finset.sum_eq_single i]
  · simp [i, vecCoord, Fin.castLE]
  · intro j _ hj
    have ne : ((o 0).val : ℤ) ≠ (j.val : ℤ) := by
      exact_mod_cast (fun e => hj (Fin.ext e.symm) : (o 0).val ≠ j.val)
    simp [sub_eq_zero, ne, vecCoord]
  · simp

private def extend (x : Tensor (CVec n)) : Tensor (CVec width) :=
  fun o => if h : (o 0).val < n then x (vecCoord ⟨(o 0).val,h⟩) else 0

private theorem prefix_extend (x : Tensor (CVec n)) (h : n ≤ width) :
    (vectorPrefix width n).eval (.cons (extend x) .nil) = .cons x .nil := by
  rw [readTuple]
  apply congrArg (fun z : Tensor (CVec n) => Tuple.cons z .nil)
  funext o
  change ((vectorPrefix width n).eval (.cons (extend x) .nil)).get .here o = x o
  rw [prefix_eval _ _ h]
  have e : vecCoord (o 0) = o := by
    funext j
    exact Fin.cases rfl (fun j => j.elim0) j
  change (if h' : (o 0).val < n then x (vecCoord ⟨(o 0).val,h'⟩) else 0) = x o
  have ho : (o 0).val < n := (o 0).isLt
  rw [dite_eq_left ho]
  exact congrArg x e

abbrev Tested (r : Region P (Tests width)) (w : Tensor P) : Prop :=
  ∀ (ε : Tensor R0) (x : Tensor (CVec width)), (∀ o, 0 < ε o) →
    r.Mem w (.cons ε (.cons x .nil))

theorem tested_of_witness (checks : List (Region P (Tests width))) (w : (certificate checks).witness)
    {r : Region P (Tests width)} (mem : r ∈ checks) :
    Tested r w.val := by
  intro ε x h
  let xs : Tuple Tensor (Tests width) := .cons ε (.cons x .nil)
  have premise : (certificate checks).premise.Mem w.val xs := ⟨h,trivial⟩
  exact member_of_fold _ _ _ _ (w.property _ premise) _ mem

private theorem static_eval (a : Values P A) (w : Tensor P)
    (ε : Tensor R0) (x : Tensor (CVec width)) :
    (static a).eval (.cons w (.cons ε (.cons x .nil))) = .cons (read a w) .nil := by
  rw [static, TensorMap.pipeMaps_eval]
  exact readTuple a w

private theorem testVector_eval (w : Tensor P) (ε : Tensor R0) (x : Tensor (CVec width)) :
    (testVector (n := n)).eval (.cons w (.cons ε (.cons x .nil))) =
      (vectorPrefix width n).eval (.cons x .nil) := by
  rw [testVector, TensorMap.pipeMaps_eval]
  rfl

private theorem slack_eval (w : Tensor P) (ε : Tensor R0) (x : Tensor (CVec width)) :
    slack.eval (.cons w (.cons ε (.cons x .nil))) = .cons ε .nil := rfl

theorem weakForm_sound (a : Values P (CMat n n)) (w : Tensor P) (h : n ≤ width)
    (check : Tested (weakForm (width := width) a) w) :
    Passes (AssemblyElimination.weakForm n) (read a w) := by
  intro xs pre
  cases xs with
  | cons ε xs =>
    cases xs with
    | cons x xs =>
      cases xs
      have value := check ε (extend x) pre.1
      unfold weakForm Region.Mem at value
      dsimp only at value
      rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval,
        static_eval, slack_eval, testVector_eval, prefix_extend x h] at value
      exact value

theorem weakTable_sound (a : Values P (Vec n)) (w : Tensor P)
    (check : Tested (weakTable (width := width) a) w) :
    Passes (AssemblyElimination.weakTable n) (read a w) := by
  intro xs pre
  cases xs with
  | cons ε xs =>
    cases xs
    have value := check ε 0 pre.1
    unfold weakTable Region.Mem at value
    dsimp only at value
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, static_eval, slack_eval] at value
    exact value

theorem positive_sound (a : Values P (Vec n)) (w : Tensor P)
    (check : Tested (positive (width := width) a) w) :
    Passes (AssemblyElimination.positiveTable n) (read a w) := by
  intro xs _
  cases xs
  have value := check (fun _ => 1) 0 (fun _ => zero_lt_one)
  unfold positive Region.Mem static at value
  rw [TensorMap.pipeMaps_eval] at value
  change allPositive [[n]] (a.eval (.cons w .nil)) at value
  rw [readTuple a] at value
  exact value

theorem vanish_sound (a : Values P (CMat nrows cols)) (w : Tensor P)
    (check : Tested (vanish (width := width) a) w) :
    TreeGauge.EntriesVanish (read a w) := by
  intro ε he
  have value := check (fun _ => ε) 0 (fun _ => he)
  unfold vanish Region.Mem static at value
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval] at value
  change allPositive [[nrows,cols]] ((TreeGauge.zeroEntries nrows cols).eval
    ((a.eval (.cons w .nil)).append (.cons (fun _ => ε) .nil))) at value
  rw [readTuple a] at value
  cases hz : (TreeGauge.zeroEntries nrows cols).eval
    (.cons (read a w) (.cons (fun _ => ε) .nil)) with
  | cons result rest =>
    change allPositive [[nrows,cols]] _ at value
    simp only [Tuple.append] at value
    rw [hz] at value
    exact value.1

end AlpogeBuckmaster.Translation.AssemblyGamma.NativeCertificate
