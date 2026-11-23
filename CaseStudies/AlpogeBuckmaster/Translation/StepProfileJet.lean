import Translation.StepPhaseDerivative
import NumericalCertificates.Auxiliary.CountedPieces
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (cellIndex cellCount)
open Polynomial Set
open scoped Topology
noncomputable section

/-- The selected derivative of the step profile, with the paper's cell convention. -/
def chartJet (S : StepProfile) (o : ℕ) (t : ℝ) : ℝ :=
  (derivative^[o] (S.piece (cellIndex S.breaks t))).eval t

theorem chartJet_zero (S : StepProfile) : chartJet S 0 = S.eval := rfl

theorem chartJet_hasDerivAt {S : StepProfile} {edge : ℝ} (valid : IsStepProfile S edge)
    (o : ℕ) (ho : o < 2) (t : ℝ) :
    HasDerivAt (chartJet S o) (chartJet S (o+1) t) t := by
  let bs := (S.breaks.drop 1).dropLast
  let f (k i : ℕ) (x : ℝ) := (derivative^[k] (S.piece i)).eval x
  have sub : bs.Sublist S.breaks := (List.dropLast_sublist _).trans (List.drop_sublist _ _)
  apply hasDerivAt_counted_piece bs (valid.sorted.sublist sub) (f o) (f (o+1))
  · intro i _ u
    rw [show f (o+1) i u = (derivative (derivative^[o] (S.piece i))).eval u by
      simp only [f, Function.iterate_succ_apply']]
    exact (derivative^[o] (S.piece i)).hasDerivAt u
  · intro i hi
    have bound : i+1 < cellCount S.breaks := by
      simp only [bs, cellCount, List.length_dropLast, List.length_drop] at hi ⊢
      omega
    have knot : bs[i] = S.breaks.getD (i+1) 0 := by
      rw [List.getD_eq_getElem _ _ (by unfold cellCount at bound; omega)]
      simp only [bs, List.getElem_dropLast, List.getElem_drop, Nat.add_comm 1 i]
    rw [knot]
    exact ⟨valid.joins (i+1) (by omega) bound o (by omega),
      valid.joins (i+1) (by omega) bound (o+1) (by omega)⟩

theorem chartJet_contDiff {S : StepProfile} {edge : ℝ} (valid : IsStepProfile S edge) :
    ContDiff ℝ 1 S.eval := by
  have first (t : ℝ) : HasDerivAt S.eval (chartJet S 1 t) t :=
    chartJet_hasDerivAt valid 0 (by decide) t
  have second (t : ℝ) : HasDerivAt (chartJet S 1) (chartJet S 2 t) t :=
    chartJet_hasDerivAt valid 1 (by decide) t
  rw [show (1 : WithTop ℕ∞) = 0+1 by rfl, contDiff_succ_iff_deriv]
  have d1 : deriv S.eval = chartJet S 1 := funext (fun t => (first t).deriv)
  rw [d1, contDiff_zero]
  exact ⟨fun t => (first t).differentiableAt, by norm_num,
    continuous_iff_continuousAt.mpr (fun t => (second t).continuousAt)⟩

theorem stepPhase_contDiffAt (w : (certificate n d).witness) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 2 (stepPhase (chartLength (n:=n) (d:=d) w.val) (decode n d w.val)) s := by
  let L := chartLength (n:=n) (d:=d) w.val
  let S := decode n d w.val
  let τ (x : ℝ) := Real.sqrt x / (Real.sqrt x + L)
  have Lpos : 0 < L := (knot_geometry w).1
  have τdiff (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : ContDiffAt ℝ 1 τ x := by
    have sqr : ContDiffAt ℝ 1 Real.sqrt x := Real.contDiffAt_sqrt hx.ne'
    exact sqr.div (sqr.add contDiffAt_const) (by exact (add_pos (Real.sqrt_pos.mpr hx) Lpos).ne')
  have der (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      deriv (stepPhase L S) x = S.eval (τ x)/Real.sqrt x*(1/(2*Real.sqrt x)) :=
    (stepPhase_hasDerivAt w hx).deriv
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr ?_ |>.contDiffAt
    (Ioi_mem_nhds hs)
  refine ⟨fun x hx => (stepPhase_hasDerivAt w hx).differentiableAt.differentiableWithinAt,
    by norm_num, ?_⟩
  apply ContDiffOn.congr _ der
  intro x hx
  have sqr : ContDiffAt ℝ 1 Real.sqrt x := Real.contDiffAt_sqrt hx.ne'
  have den : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have eval : ContDiffAt ℝ 1 S.eval (τ x) := (chartJet_contDiff (isStepProfile w)).contDiffAt
  exact (((eval.comp x (τdiff x hx)).div sqr den.ne').mul
    (contDiffAt_const.div ((contDiffAt_const (c := (2 : ℝ))).mul sqr) (by positivity))).contDiffWithinAt

end
end AlpogeBuckmaster.Translation.StepPhase
