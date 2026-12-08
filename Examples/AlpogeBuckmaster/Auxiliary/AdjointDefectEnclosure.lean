import Certificate.AdjointDefectEnclosure
import Auxiliary.AdjointEnclosureChecks
import Auxiliary.AdjointEnclosureRadial
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode MeasureTheory Breakdown ShiftEnclosure

noncomputable section

private def scalarCoord : Coord [] := fun i => Fin.elim0 i

set_option maxHeartbeats 750000

def read (p : TensorMap [P] [A]) (w : Tensor P) : Tensor A :=
  (p.eval (.cons w .nil)).get .here

def cap (s : EnergyLayout P m k) (w : Tensor P) : ℝ :=
  read s.bound w scalarCoord

def sampleArgs (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space) :
    Tuple Tensor [P,Vec k,R0,Vec 3] :=
  .cons w (.cons (fun u => q (u 0)) (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))

def sampleVector (s : EnergyLayout P m k) (w : Tensor P) (q : Fin k → ℝ)
    (σ : ℝ) (y : Space) : Space :=
  WithLp.toLp 2 fun i => (s.sample.eval (sampleArgs w q σ y)).get .here (vecCoord i)

private theorem sample_tensor (s : EnergyLayout P m k) (w : Tensor P) (q : Fin k → ℝ)
    (σ : ℝ) (y : Space) :
    (s.sample.eval (sampleArgs w q σ y)).get .here = vectorTensor (sampleVector s w q σ y) := by
  funext u
  have hc : vecCoord (u 0) = u := by
    funext a
    exact Fin.cases rfl (fun b => Fin.elim0 b) a
  exact congrArg ((s.sample.eval (sampleArgs w q σ y)).get .here) hc.symm

private def tests (q : Fin k → ℝ) (σ : ℝ) (y : Space) (ε : ℝ) : Tuple Tensor (Tests k) :=
  .cons (fun _ => ε) (.cons (fun u => q (u 0)) (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))

private theorem tuple_one (v : Tuple Tensor [A]) : v = .cons (v.get .here) .nil := by
  cases v with | cons _ v =>
  cases v
  rfl

private theorem energyArgs_eval (s : EnergyLayout P m k) (w : Tensor P)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) (ε : ℝ) :
    (energyArgs s).eval (.cons w (tests q σ y ε)) =
      AdjointEnclosure.radialTestArgs (read s.knots w) (read s.heights w) (cap s w) (cap s w)
        y (sampleVector s w q σ y) ε := by
  simp only [energyArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((((s.knots.eval (.cons w .nil)).append (s.heights.eval (.cons w .nil))).append
      ((s.bound.eval (.cons w .nil)).append (s.bound.eval (.cons w .nil)))).append
      (.cons (vectorTensor y) .nil)).append ((s.sample.eval (sampleArgs w q σ y)).append
        (.cons (a := R0) (fun _ => ε) .nil)) = _
  have hk : s.knots.eval (.cons w .nil) = .cons (read s.knots w) .nil := tuple_one _
  have hh : s.heights.eval (.cons w .nil) = .cons (read s.heights w) .nil := tuple_one _
  have hcap : read s.bound w = fun _ => cap s w := by
    funext o
    have h : o = scalarCoord := funext fun i => Fin.elim0 i
    rw [h]
    rfl
  have hb : s.bound.eval (.cons w .nil) = .cons (fun _ => cap s w) .nil := (tuple_one _).trans
    (congrArg (fun b : Tensor R0 => (Tuple.cons b .nil : Tuple Tensor [R0])) hcap)
  have hs : s.sample.eval (sampleArgs w q σ y) = .cons (vectorTensor (sampleVector s w q σ y)) .nil :=
    (tuple_one _).trans (congrArg (fun b : Tensor (Vec 3) => (Tuple.cons b .nil : Tuple Tensor [Vec 3])) (sample_tensor s w q σ y))
  rw [hk, hh, hb, hs]
  rfl

private theorem radial_positive (v : Tuple Tensor [Vec (m+2),R0,R0,R0,R0]) :
    allPositive [[m+2],[],[],[],[]] v →
    (∀ i, 0 < v.get .here i) ∧ 0 < v.get (.next .here) scalarCoord ∧
    0 < v.get (.next (.next .here)) scalarCoord ∧
    0 < v.get (.next (.next (.next .here))) scalarCoord := by
  cases v with | cons _ v =>
  cases v with | cons _ v =>
  cases v with | cons _ v =>
  cases v with | cons _ v =>
  cases v with | cons _ v =>
  cases v
  intro h
  exact ⟨h.1, h.2.1 _, h.2.2.1 _, h.2.2.2.1 _⟩

attribute [local irreducible] Region.Mem

private theorem energy_checks (s : EnergyLayout P m k) (w : (energyCertificate s).witness)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) (ε : ℝ) (he : 0 < ε) :
    let knots := read s.knots w.val
    let heights := read s.heights w.val
    let cap := cap s w.val
    (∀ i : Fin (m+2), 0 < heights (vecCoord i)+ε) ∧
    0 < cap^2 - (mass m 2 (.next .here) .here).eval (.cons heights (.cons knots .nil)) scalarCoord + ε ∧
    0 < radialEnvelope (m+1) (vectorEntry knots) (vectorEntry heights) ‖y‖ -
      ‖sampleVector s w.val q σ y‖ + ε ∧ 0 < cap + ε := by
  have hp : (energyCertificate s).premise.Mem w.val (tests q σ y ε) := by
    unfold Region.Mem
    change (∀ _ : Coord [], 0 < ε) ∧ True
    exact ⟨fun _ => he, trivial⟩
  have pass := w.property _ hp
  unfold energyCertificate Region.Mem at pass
  rw [TensorMap.pipeMaps_eval, energyArgs_eval] at pass
  have h := radial_positive _ pass
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · simpa only [AdjointEnclosure.radial_heights_eval] using h.1 (vecCoord i)
  · simpa only [AdjointEnclosure.radial_budget_eval] using h.2.1
  · simpa only [AdjointEnclosure.radial_pointwise_eval] using h.2.2.1
  · simpa only [AdjointEnclosure.radial_l2_sign_eval] using h.2.2.2

theorem cap_nonneg (s : EnergyLayout P m k) (w : (energyCertificate s).witness) :
    0 ≤ cap s w.val :=
  (nonnegative_iff_positive_slack _).2 (fun ε he => (energy_checks s w (fun _ => 0) 0 0 ε he).2.2.2)

/-- The sample need only bound the density on the parameter and time interval
used by the paper integral. -/
theorem period_energy (s : EnergyLayout P m k) (w : (energyCertificate s).witness)
    (q : Fin k → ℝ) (f : ℝ → Space → ℝ)
    (origin : vectorEntry (read s.knots w.val) 0 = 0)
    (ordered : ∀ i < m+1, vectorEntry (read s.knots w.val) i < vectorEntry (read s.knots w.val) (i+1))
    (density_le : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ y, f σ y ≤ ‖sampleVector s w.val q σ y‖^2) :
    periodLIntegral f ≤ ENNReal.ofReal ((cap s w.val)^2) := by
  let knots := read s.knots w.val
  let heights := read s.heights w.val
  let B := cap s w.val
  have heights_nonneg (i : ℕ) (hi : i ≤ m+1) : 0 ≤ vectorEntry heights i := by
    let j : Fin (m+2) := ⟨i, by omega⟩
    rw [vectorEntry, dite_eq_left j.isLt]
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have h := energy_checks s w q 0 0 ε he
    exact h.1 j
  have budget : (mass m 2 (.next .here) .here).eval (.cons heights (.cons knots .nil)) scalarCoord ≤ B^2 := by
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have h := energy_checks s w q 0 0 ε he
    exact h.2.1
  have pointwise (σ : ℝ) (y : Space) :
      ‖sampleVector s w.val q σ y‖ ≤ radialEnvelope (m+1) (vectorEntry knots) (vectorEntry heights) ‖y‖ := by
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have h := energy_checks s w q σ y ε he
    exact h.2.2.1
  unfold periodLIntegral
  calc
    _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (B^2) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro σ hσ
      refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (density_le σ hσ y)).trans ?_
      exact AdjointEnclosure.radial_size_bound m 2 le_rfl knots heights
        (sampleVector s w.val q σ) B scalarCoord origin ordered heights_nonneg (pointwise σ) budget
    _ = _ := by simp [lintegral_const, Real.volume_Icc, B]

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
