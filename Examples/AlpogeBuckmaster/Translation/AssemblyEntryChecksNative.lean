import Certificate.AssemblyEntryChecksNative
import Translation.TreeCandidateProgramTools
import Translation.AssemblyCellLayer
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open AssemblyRows AssemblyCellBlocks TreeGauge
noncomputable section
set_option maxHeartbeats 300000
variable {P : TensorTy} {ts : List TensorTy} {rows count n rank cols mid : ℕ}

private def reads (w : Tensor P) : {shapes : List TensorTy} → Tuple (Values P) shapes → Tuple Tensor shapes
  | _, .nil => .nil
  | _, .cons a rest => .cons (read a w) (reads w rest)

private theorem collect_eval (maps : Tuple (Values P) ts) (w : Tensor P) :
    (collect maps).eval (.cons w .nil) = reads w maps := by
  induction maps with
  | nil => rfl
  | cons a ms ih => rw [collect_cons_eval, ih]; rfl

private theorem withSlack_eval (maps : Tuple (Values P) ts) (w : Tensor P)
    (xs : Tuple Tensor Queries) :
    (withSlack maps).eval (.cons w xs) =
      (reads w maps).append (.cons (xs.get (.next .here)) .nil) := by
  cases xs with
  | cons x xs =>
    cases xs with
    | cons ε rest =>
      cases rest
      simp only [withSlack, TensorMap.pairMaps_eval, static_eval, collect_eval]
      rfl

private abbrev passed (r : Region P Queries) (w : Tensor P) : Prop :=
  ∀ ε > 0, r.Mem w (tests (fun _ : Fin 0 => 0) ε)

private theorem run_mem {ss : List Shape} (a : Tuple (Values P) ts)
    (f : TensorMap (ts ++ [R0]) (ss.map fun shape => (⟨.real,shape⟩ : TensorTy)))
    (w : Tensor P) (ε : ℝ) :
    (run a f).Mem w (tests (fun _ : Fin 0 => 0) ε) ↔
      allPositive ss (f.eval ((reads w a).append (Tuple.cons (a := R0) (fun _ => ε) .nil))) := by
  rw [run, kernel_mem, withSlack_eval]
  rfl

theorem rowOwnership_sound (a : Values P (Flags rows)) (b : Values P (Flags count))
    (w : Tensor P) (h : passed (rowOwnership a b) w) : OwnershipChecks (read a w) (read b w) :=
  fun ε he =>
    (run_mem (ss := [[rows], [count]]) (.cons a (.cons b .nil)) (ownership rows count) w ε).mp (h ε he)

theorem positiveVector_sound (a : Values P (Vec n)) (w : Tensor P)
    (h : passed (positiveVector a) w) : ∀ o, 0 < read a w o := by
  have check := h 1 zero_lt_one
  unfold positiveVector Region.Mem at check
  rw [static_eval, readTuple] at check
  exact check.1

theorem kappa_sound (a : Values P (Vec 2)) (w : Tensor P) (h : passed (kappa a) w) :
    ∀ ε > 0, allPositive [[2]] (slackenedCosts.eval
      (.cons (read a w) (.cons (fun _ => ε) .nil))) :=
  fun ε he => (run_mem (ss := [[2]]) (.cons a .nil) slackenedCosts w ε).mp (h ε he)

theorem factor_sound (a : Values P (CMat rows rows)) (f : Values P (CMat rank rows))
    (w : Tensor P) (h : passed (factor a f) w) : FactorChecks (read a w) (read f w) :=
  fun ε he =>
    (run_mem (ss := [[rows, rows]]) (.cons a (.cons f .nil)) (factorResidual rows rank) w ε).mp (h ε he)

theorem tail_sound (a : Values P (Vec n)) (w : Tensor P) (h : passed (tail a) w) :
    Passes (AssemblyElimination.weakTable n) (read a w) := by
  intro xs premise
  cases xs with
  | cons slack rest =>
    cases rest
    let o : Coord [] := fun i => i.elim0
    have he : 0 < slack o := premise.1 o
    have eq : (fun _ : Coord [] => slack o) = slack := by
      funext i
      congr 1
      funext j
      exact j.elim0
    have check := h (slack o) he
    unfold tail Region.Mem at check
    rw [TensorMap.pipeMaps_eval, withSlack_eval] at check
    change allPositive _ (((AssemblyElimination.weakTable n).conclusion.residuals).eval
      (.cons (read a w) (.cons (fun _ => slack o) .nil))) at check
    rw [eq] at check
    exact check

private theorem positiveMatrix (z : Tuple Tensor [Mat rows cols]) (h : allPositive [[rows,cols]] z) :
    ∀ o, 0 < z.get .here o := by
  cases z with
  | cons a rest => exact h.1

theorem vanish_sound (a : Values P (CMat rows cols)) (w : Tensor P)
    (h : passed (vanish a) w) : EntriesVanish (read a w) := by
  intro ε he
  have pos := (run_mem (ss := [[rows,cols]]) (.cons a .nil) (zeroEntries rows cols) w ε).mp (h ε he)
  change allPositive [[rows,cols]] ((zeroEntries rows cols).eval
    (.cons (read a w) (.cons (fun _ => ε) .nil))) at pos
  exact positiveMatrix _ pos

theorem product_sound (a : Values P (CMat rows mid)) (b : Values P (CMat mid cols))
    (w : Tensor P) (h : passed (product a b) w) :
    EntriesVanish (productValue (read a w) (read b w)) := by
  have hz := vanish_sound _ w h
  rw [read_pairKernel] at hz
  exact hz

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
