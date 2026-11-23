import Translation.PairSurrogateActuator
import Auxiliary.AssemblyEliminationChecks
import Translation.EntryChargeDataPairs

namespace AlpogeBuckmaster.Translation.PairSurrogate

open NumericalCertificates RealNode
open Breakdown Breakdown.CertCell AssemblyGamma AssemblyElimination
open Breakdown.CellCert.CellAnalysis Breakdown.CoerciveWeak
open MeasureTheory
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

def difference (P : Profiles D degree) (K : Fin D.mesh.count) (i : Fin k)
    (ι : Label) (p : ℝ × ℝ) (c : Grad) : ℂ :=
  CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) c.1 c.2 p -
    P.decode K (.inl i) ι p c.1 c.2

theorem exact_of_zero_envelope (P : Profiles D degree) (K : Fin D.mesh.count)
    (i : Fin k) (ι : Label) (p : ℝ × ℝ) (c : Grad)
    (h : Real.sqrt (cnormSq (difference P K i ι p)) ≤ 0) :
    P.decode K (.inl i) ι p c.1 c.2 =
      CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) c.1 c.2 p := by
  have nonneg : 0 ≤ cnormSq (difference P K i ι p) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : cnormSq (difference P K i ι p) = 0 :=
    (Real.sqrt_eq_zero nonneg).mp (le_antisymm h (Real.sqrt_nonneg _))
  have hn : ‖difference P K i ι p c‖ ^ 2 ≤ cnormSq (difference P K i ι p) :=
    Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖difference P K i ι p j‖)
      (Finset.mem_univ c)
  rw [hs] at hn
  have zero : ‖difference P K i ι p c‖ = 0 := by
    nlinarith [norm_nonneg (difference P K i ι p c)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp zero)).symm

/-- The polynomial represents an upper bound for the norm of the true error.
Its exact radial moment gives a finite integral allowance. -/
def envelopeMoment (box : CellBox) (E : Poly) : ℝ :=
  (finitePair box (MvPolynomial.X 0) E E).re

theorem error_integral_le {F : GivenShape.GivenShapeEntry k} (act : ActuatorModes D F)
    (P : Profiles D degree) (K : Fin D.mesh.count) (valid : IsCellBox (D.mesh.box K))
    (i : Fin k) (ι : Label) (E : Poly)
    (bound : ∀ p ∈ (D.mesh.box K).rect,
      Real.sqrt (cnormSq (difference P K i ι p)) ≤ ‖atPoint p E‖) :
    (∫ p in (D.mesh.box K).rect, p.1 * ∑ a : Fin 3, ∑ b : Fin 3,
      ‖P.decode K (.inl i) ι p a b -
        CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) a b p‖ ^ 2) ≤
      envelopeMoment (D.mesh.box K) E := by
  let box := D.mesh.box K
  let f (p : ℝ × ℝ) := p.1 * cnormSq (difference P K i ι p)
  let g (p : ℝ × ℝ) := p.1 * ‖atPoint p E‖ ^ 2
  have squares (p : ℝ × ℝ) : cnormSq (difference P K i ι p) =
      ∑ a : Fin 3, ∑ b : Fin 3, ‖P.decode K (.inl i) ι p a b -
        CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) a b p‖ ^ 2 := by
    unfold cnormSq
    rw [Fintype.sum_prod_type]
    simp only [difference]
    simp_rw [norm_sub_rev]
  simp_rw [← squares]
  change (∫ p in box.rect, f p) ≤ envelopeMoment box E
  have hg : IntegrableOn g box.rect :=
    (continuous_fst.mul ((continuous_atPoint E).norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hm : Measurable f := by
    apply measurable_fst.mul
    change Measurable (fun p => ∑ c : Grad, ‖difference P K i ι p c‖ ^ 2)
    apply Finset.measurable_sum
    intro c _
    have prof := (continuous_atPoint (P.poly K ι (.inl i) c)).measurable
    exact (((act.gradient_measurable i ι c).sub prof).norm).pow_const 2
  have hn : 0 ≤ᵐ[volume.restrict box.rect] f := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc :
      MeasurableSet box.rect)] with p hp
    exact mul_nonneg (valid.r_order.1.trans hp.1.1)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hfg : f ≤ᵐ[volume.restrict box.rect] g := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc :
      MeasurableSet box.rect)] with p hp
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) (bound p hp) 2
    have nonneg : 0 ≤ cnormSq (difference P K i ι p) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt nonneg] at hs
    exact mul_le_mul_of_nonneg_left hs (valid.r_order.1.trans hp.1.1)
  have hf : IntegrableOn f box.rect :=
    integrable_of_le_of_le hm.aestronglyMeasurable hn hfg (integrable_zero _ _ _) hg
  rw [envelopeMoment, finitePair_self_real box valid _ E Prod.fst
    (fun p => by simp [atPoint]), CellBox.normSqOn]
  exact integral_mono_ae hf hg hfg

/-- Error polynomials are indexed by the actual slack labels from the
cell-calculus decoder. The cap is the cell's surrogate error allowance. -/
structure ErrorTables (R : CellCalculus.CellCalculusEntry D) (degree : ℕ) where
  envelope : ∀ K : Fin D.mesh.count,
    Tensor ⟨.complex, [Fintype.card (R.pairSlackLabels K), k, degree+1, degree+1]⟩
  cap : Tensor (Vec D.mesh.count)

def ErrorTables.polynomial (B : ErrorTables R degree) (K : Fin D.mesh.count)
    (ι : R.pairSlackLabels K) (i : Fin k) : Poly :=
  physical (d := degree) fun a b => B.envelope K
    (Fin.cases (Fintype.equivFin (R.pairSlackLabels K) ι)
      (Fin.cases i (Fin.cases a (Fin.cases b (fun j => Fin.elim0 j)))))

def ErrorTables.errorCap (B : ErrorTables R degree) (K : Fin D.mesh.count) : ℝ :=
  B.cap (vecCoord K)

def ErrorTables.charge (B : ErrorTables R degree) (K : Fin D.mesh.count) : ℝ :=
  ∑ ι : R.pairSlackLabels K, (4 * R.pairSlackWeight K ι.1)⁻¹ *
    ∑ i, envelopeMoment (D.mesh.box K) (B.polynomial K ι i)

abbrev Passes (c : Certificate P Q) (w : Tensor P) : Prop :=
  ∀ xs, c.premise.Mem w xs → c.conclusion.Mem w xs

structure ErrorTables.BudgetChecks (B : ErrorTables R degree) (e : ℝ) : Prop where
  cell : ∀ K, Passes (weakTable 1) (fun _ => B.errorCap K - B.charge K)
  total : Passes (weakTable 1) (fun _ => e - ((∑ K, R.kappaCost K) + ∑ K, B.errorCap K))

theorem ErrorTables.charge_le (B : ErrorTables R degree) {e : ℝ}
    (h : B.BudgetChecks e) (K : Fin D.mesh.count) : B.charge K ≤ B.errorCap K :=
  sub_nonneg.mp (weakTable_nonneg ⟨_, h.cell K⟩ 0)

theorem ErrorTables.total_le (B : ErrorTables R degree) {e : ℝ} (h : B.BudgetChecks e) :
    (∑ K, R.kappaCost K) + ∑ K, B.errorCap K ≤ e :=
  sub_nonneg.mp (weakTable_nonneg ⟨_, h.total⟩ 0)

end
end AlpogeBuckmaster.Translation.PairSurrogate
