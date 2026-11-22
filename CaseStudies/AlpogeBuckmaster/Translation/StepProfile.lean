import Auxiliary.StepIntegral
import Claims
import Mathlib.Data.List.OfFn

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (cellIndex)
noncomputable section

/-- The authors' piece table, with zero extension beyond the encoded cells. -/
def decode (n d : ℕ) (w : Tensor (Data n d)) : StepProfile where
  breaks := List.ofFn (fun i : Fin (n+3) => knotTable n d w (vecCoord i))
  piece j := if h : j < n+2 then ∑ p : Fin (d+1),
    Polynomial.monomial p.val (coefficients n d w (pairCoord ⟨j,h⟩ p)) else 0

theorem piece_eval (w : Tensor (Data n d)) (j : Fin (n+2)) (t : ℝ) :
    ((decode n d w).piece j.val).eval t =
      ∑ p : Fin (d+1), coefficients n d w (pairCoord j p) * t^p.val := by
  simp [decode,j.isLt,Polynomial.eval_finsetSum,Polynomial.eval_monomial]

theorem breaks_sorted (w : (certificate n d).witness) : (decode n d w.val).breaks.Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr (knot_geometry w).2.2.2

private theorem interior (k : Fin (n+3) → ℝ) :
    ((List.ofFn k).drop 1).dropLast = List.ofFn (fun i : Fin (n+1) => k i.succ.castSucc) := by
  rw [List.ofFn_succ]
  change (List.ofFn (fun i : Fin (n+2) => k i.succ)).dropLast = _
  rw [List.ofFn_succ_last,List.dropLast_concat]
  rfl

private theorem prefix_count (f : Fin m → ℝ) (t : ℝ) (a : ℕ)
    (split : ∀ j, f j ≤ t ↔ j.val < a) :
    ((List.ofFn f).filter (fun x => decide (x ≤ t))).length = min m a := by
  induction m with
  | zero => simp [List.ofFn_zero]
  | succ m ih =>
    rw [List.ofFn_succ_last,List.filter_append,List.length_append]
    rw [ih (fun j => f j.castSucc) (fun j => split j.castSucc)]
    have last : f (Fin.last m) ≤ t ↔ m < a := split (Fin.last m)
    by_cases h : m < a
    · simp [last.mpr h]; omega
    · have no : ¬ f (Fin.last m) ≤ t := fun he => h (last.mp he)
      simp [no]; omega

/-- On each half-open knot interval, the paper's cellIndex selects the same
polynomial row used by the finite contraction. -/
theorem eval_on_cell (w : (certificate n d).witness) (j : Fin (n+2)) (t : ℝ)
    (hl : knotTable n d w.val (vecCoord j.castSucc) ≤ t) (hu : t < knotTable n d w.val (vecCoord j.succ)) :
    (decode n d w.val).eval t = ((decode n d w.val).piece j.val).eval t := by
  let k := fun i : Fin (n+3) => knotTable n d w.val (vecCoord i)
  have mono : StrictMono k := (knot_geometry w).2.2.2
  have index : cellIndex (List.ofFn k) t = j.val := by
    unfold cellIndex
    rw [interior]
    have split (i : Fin (n+1)) : k i.succ.castSucc ≤ t ↔ i.val < j.val := by
      constructor
      · intro h
        by_contra! hn
        have cmp : j.succ ≤ i.succ.castSucc := by change j.val+1 ≤ i.val+1; omega
        exact (not_lt_of_ge ((mono.monotone cmp).trans h)) hu
      · intro h
        have cmp : i.succ.castSucc ≤ j.castSucc := by change i.val+1 ≤ j.val; omega
        exact (mono.monotone cmp).trans hl
    rw [prefix_count _ _ _ split,Nat.min_eq_right (Nat.le_of_lt_succ j.isLt)]
  unfold StepProfile.eval
  exact congrArg (fun m => ((decode n d w.val).piece m).eval t) index

/-- The authors' selector stays on the final cell at and above its lower knot. -/
theorem eval_final_cell (w : (certificate n d).witness) (t : ℝ)
    (hl : knotTable n d w.val (vecCoord (Fin.last (n+1)).castSucc) ≤ t) :
    (decode n d w.val).eval t = ((decode n d w.val).piece (n+1)).eval t := by
  let k := fun i : Fin (n+3) => knotTable n d w.val (vecCoord i)
  have mono : StrictMono k := (knot_geometry w).2.2.2
  have index : cellIndex (List.ofFn k) t = n+1 := by
    unfold cellIndex
    rw [interior,List.filter_eq_self.mpr ?_,List.length_ofFn]
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    apply decide_eq_true
    exact (mono.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))).trans hl
  exact congrArg (fun m => ((decode n d w.val).piece m).eval t) index

/-- Physical-radius integrals of the paper's decoded polynomial pieces give
the first DSL output on the witness's own clipped intervals. -/
theorem evaluate_piece_integrals (w : (certificate n d).witness) (s : ℝ) (o : Coord []) :
    ((evaluate n d).eval (.cons w.val (.cons (fun _ => s) .nil))).get .here o =
      ∑ i : Fin (n+1), ∫ r in chartRadius (chartLength (n:=n) (d:=d) w.val) (lowerKnot n d w.val i)..
          chartRadius (chartLength (n:=n) (d:=d) w.val) (clipped n d w.val s i),
        (((decode n d w.val).piece i.succ.val).eval (r/(r+chartLength (n:=n) (d:=d) w.val)))/r := by
  refine (evaluate_integral w s o).trans ?_
  simp only [piece_eval]

end
end AlpogeBuckmaster.Translation.StepPhase
