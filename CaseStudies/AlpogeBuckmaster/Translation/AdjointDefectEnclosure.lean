import Auxiliary.AdjointDefectEnclosure
import Auxiliary.AdjointDefectBounds
import Translation.AdjointBoundsDefect
import Translation.PotentialEntries

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode MeasureTheory Breakdown Breakdown.AdjointDefect
open Breakdown.CertCell Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation

noncomputable section

attribute [local irreducible] Region.Mem allPositive energyCertificate
attribute [local irreducible] freeBudget pinBudget Adjoint.total Adjoint.totalArguments

set_option maxHeartbeats 700000

/-- A radial energy row on the same candidate tensor as the decoded fields.
`density_le` compares the point evaluator on one period and the requested
paper parameter set. -/
structure EnergyChecks {P : TensorTy} (v : Tensor P) (m : ℕ) {k : ℕ}
    (S : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ → Space → ℝ) (B : ℝ) where
  layout : EnergyLayout P m k
  pass : ∀ xs, (energyCertificate layout).premise.Mem v xs → (energyCertificate layout).conclusion.Mem v xs
  origin : vectorEntry (read layout.knots v) 0 = 0
  ordered : ∀ i < m+1, vectorEntry (read layout.knots v) i <
    vectorEntry (read layout.knots v) (i+1)
  cap_eq : cap layout v = B
  density_le : ∀ q ∈ S, ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ y, f q σ y ≤ ‖sampleVector layout v q σ y‖^2

theorem EnergyChecks.nonneg {v : Tensor P} {S : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → ℝ → Space → ℝ} {B : ℝ} (h : EnergyChecks v m S f B) : 0 ≤ B :=
  h.cap_eq ▸ cap_nonneg h.layout ⟨v,h.pass⟩

theorem EnergyChecks.bound {v : Tensor P} {S : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → ℝ → Space → ℝ} {B : ℝ} (h : EnergyChecks v m S f B) (q) (hq : q ∈ S) :
    periodLIntegral (f q) ≤ ENNReal.ofReal (B^2) :=
  h.cap_eq ▸ period_energy h.layout ⟨v,h.pass⟩ q (f q) h.origin h.ordered (h.density_le q hq)

theorem EnergyChecks.bound_const {v : Tensor P} {f : ℝ → Space → ℝ} {B : ℝ}
    (h : EnergyChecks v m (Set.univ : Set (Fin k → ℝ)) (fun _ => f) B) :
    periodLIntegral f ≤ ENNReal.ofReal (B^2) :=
  h.bound (fun _ => 0) (Set.mem_univ _)

private def freeTerm (r : AdjointDefectEntry k) (i : Fin k) (q : Fin k → ℝ) (σ : ℝ) (y : Space) : Space :=
  transposeApply (fderiv ℝ (r.free q i σ) y) (r.field σ y)

/-- Norm profiles and scalar budgets used by both the direct and the
finite-difference formulations of the unfitted adjoint row. -/
structure RowChecksCore {P : TensorTy} (v : Tensor P) (m : ℕ) (d : ExtendedCertificateData k)
    (j : Fin k) (r : AdjointDefectEntry k) where
  theta : EnergyChecks v m (Set.univ : Set (Fin k → ℝ))
    (fun _ σ y => ‖r.centrePotential.theta σ y‖^2) r.centreNumbers.theta
  phi : EnergyChecks v m (Set.univ : Set (Fin k → ℝ))
    (fun _ σ y => matSq (fderiv ℝ (r.centrePotential.phi σ) y)) r.centreNumbers.phiGrad
  flux : EnergyChecks v m (Set.univ : Set (Fin k → ℝ))
    (fun _ σ y => matSq (r.centrePotential.flux σ y)) r.centreNumbers.flux
  free_value : EnergyChecks v m d.params (fun q σ y =>
    (∑ i, r.freeWeight i * ‖r.free q i σ y‖^2) * ‖r.field σ y‖^2) r.freeValue
  dual : Fin k → ℝ
  pin_error : EnergyChecks v m (Set.univ : Set (Fin k → ℝ))
    (fun _ σ y => ‖∑ l, r.pinCoef l • (r.pins.potential l σ y - r.pins.generator l σ y)‖^2) r.pinError
  free_budget : ∀ ε > 0, allPositive [[k],[],[]]
    ((freeBudget k).eval (freeArgs r.freeWeight dual r.freeDual ε))
  pin_budget : ∀ ε > 0, allPositive [[],[]]
    ((pinBudget k).eval (pinArgs r.pinCoef r.pinCoefNorm ε))
  total : ∀ ε > 0, allPositive [[]] ((Adjoint.total k).eval (Adjoint.totalArguments d j r ε))

/-- The radial bounds are combined after taking the limits of the packed
secants. A derivative estimate can hold almost everywhere in space. -/
structure RowSecantChecks {P : TensorTy} (v : Tensor P) (m : ℕ) (d : ExtendedCertificateData k)
    (j : Fin k) (r : AdjointDefectEntry k) extends RowChecksCore v m d j r where
  centre_nonneg : 0 ≤ r.centreNumbers.remainder
  centre_dual : ∀ q ∈ d.params,
    DualBounded (remainderField d.weight (r.centreResidual q) r.pinFlux r.centrePotential)
      r.centreNumbers.remainder
  free_dual : ∀ i q, q ∈ d.params → DualBounded (fun σ y => freeTerm r i q σ y) (dual i)
  time_dual : DualBounded (timeDerivative r.field) r.timeDual
  pin_round_nonneg : 0 ≤ r.pinRound
  pin_round : ∀ c : Fin k → ℝ,
    periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y))) ≤
      ENNReal.ofReal (r.pinRound ^ 2 * ∑ l, c l ^ 2)

/-- The direct formulation compares the actual derivative density pointwise
and supplies measurability for the weighted dual terms. -/
structure RowChecks {P : TensorTy} (v : Tensor P) (m : ℕ) (d : ExtendedCertificateData k)
    (j : Fin k) (r : AdjointDefectEntry k) extends RowChecksCore v m d j r where
  centre : EnergyChecks v m d.params (fun q σ y => ‖y‖^2 *
    ‖remainderField d.weight (r.centreResidual q) r.pinFlux r.centrePotential σ y‖^2)
    (r.centreNumbers.remainder / 2)
  centre_meas : ∀ q ∈ d.params, AEStronglyMeasurable
    (fun z : ℝ × Space => remainderField d.weight (r.centreResidual q) r.pinFlux r.centrePotential z.1 z.2) volume
  free : ∀ i, EnergyChecks v m d.params (fun q σ y => ‖y‖^2 * ‖freeTerm r i q σ y‖^2) (dual i / 2)
  free_meas : ∀ i q, q ∈ d.params → AEStronglyMeasurable
    (fun z : ℝ × Space => freeTerm r i q z.1 z.2) volume
  time : EnergyChecks v m (Set.univ : Set (Fin k → ℝ))
    (fun _ σ y => ‖y‖^2 * ‖timeDerivative r.field σ y‖^2) (r.timeDual / 2)
  time_meas : AEStronglyMeasurable (fun z : ℝ × Space => timeDerivative r.field z.1 z.2) volume
  pin_round : EnergyChecks v m (Set.univ : Set (Fin k → ℝ))
    (fun _ σ y => ∑ l, matSq (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y)) r.pinRound

theorem RowSecantChecks.sound {v : Tensor P} {d : ExtendedCertificateData k} {j : Fin k}
    {r : AdjointDefectEntry k} (h : RowSecantChecks v m d j r) (hf : r.fittedSet = ∅)
    (scale : ∀ i ∈ d.adjointSetᶜ, d.scale i ≠ 0)
    (coord : ∀ i, coordRadius d i ≤ r.coordBound i) : AdjointDefectBounded d j r := by
  obtain ⟨weight, freeSign, freeCharge⟩ := AdjointDefectEnclosure.free_budget _ _ _ h.free_budget
  obtain ⟨pinSign,pinCharge⟩ := AdjointDefectEnclosure.pin_budget _ _ h.pin_budget
  have noFitted : r.fittedSetᶜ = Finset.univ := by rw [hf, Finset.compl_empty]
  have norms : PotentialNorms r.centrePotential r.centreNumbers :=
    ⟨h.theta.nonneg, h.phi.nonneg, h.flux.nonneg, h.centre_nonneg,
      h.theta.bound_const, h.phi.bound_const, h.flux.bound_const⟩
  refine Adjoint.adjointDefectBounded_of_checks d j r h.total scale coord norms
    h.centre_dual (by simp [hf]) (by simp [hf]) (fun i _ => weight i) h.free_value.nonneg freeSign
    (fun q hq => ?_) ⟨h.dual, fun i _ q hq => h.free_dual i q hq, ?_⟩ h.time_dual
    h.pin_error.nonneg h.pin_round_nonneg h.pin_error.bound_const h.pin_round pinSign pinCharge
  · simpa only [noFitted] using h.free_value.bound q hq
  · simpa only [noFitted] using freeCharge

def RowChecks.toSecantChecks {v : Tensor P} {d : ExtendedCertificateData k} {j : Fin k}
    {r : AdjointDefectEntry k} (h : RowChecks v m d j r) : RowSecantChecks v m d j r where
  toRowChecksCore := h.toRowChecksCore
  centre_nonneg := by linarith only [h.centre.nonneg]
  centre_dual q hq := dual_of_weighted _ _ (by linarith only [h.centre.nonneg])
    (h.centre_meas q hq) (h.centre.bound q hq)
  free_dual i q hq := dual_of_weighted _ _ (by linarith only [(h.free i).nonneg])
    (h.free_meas i q hq) ((h.free i).bound q hq)
  time_dual := dual_of_weighted _ _ (by linarith only [h.time.nonneg]) h.time_meas h.time.bound_const
  pin_round_nonneg := h.pin_round.nonneg
  pin_round := pin_round_of_energy d r h.pin_round.bound_const

theorem RowChecks.sound {v : Tensor P} {d : ExtendedCertificateData k} {j : Fin k} {r : AdjointDefectEntry k}
    (h : RowChecks v m d j r) (hf : r.fittedSet = ∅)
    (scale : ∀ i ∈ d.adjointSetᶜ, d.scale i ≠ 0)
    (coord : ∀ i, coordRadius d i ≤ r.coordBound i) : AdjointDefectBounded d j r :=
  h.toSecantChecks.sound hf scale coord

/-- Use the installed centre potentials and pin fields in the same rows that
carry the paper's adjoint links. -/
theorem adjoint_defects {v : Tensor P} {D : CellLayerData k C nE nM}
    {R : ProfileShapeEntry k} {Z : AdjointShapeEntry k} {O : OffsetExpansionEntry k}
    {r : Fin k → AdjointDefectEntry k} (links : AdjointEntryLinks D R Z O r)
    (checks : ∀ j ∈ D.cert.adjointSet, RowChecks v m D.cert j (r j))
    (scale : ∀ i ∈ D.cert.adjointSetᶜ, D.cert.scale i ≠ 0)
    (coord : ∀ j ∈ D.cert.adjointSet, ∀ i, coordRadius D.cert i ≤ (r j).coordBound i) :
    ∀ j ∈ D.cert.adjointSet, AdjointDefectBounded D.cert j (r j) :=
  fun j hj => (checks j hj).sound (links.fitted_empty j hj) scale (coord j hj)

/-- A passing potential-table witness and the energy rows refer to the same
tensor. The defect conclusion uses the installed pin matrix and potentials. -/
theorem potentialEntries_adjointDefects
    (regularity : ∀ J : Breakdown.CertCell.GivenShape.GivenJetData,
      Breakdown.CertCell.GivenShape.IsGivenJetData J → Breakdown.CertCell.GivenShape.IsTimeFieldData J.model)
    (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (D : CellLayerData k C nE nM) (mesh : D.mesh = PotentialEntry.decodedMesh s w.val)
    (active : D.cert.adjointSet ⊆ s.active) (rows : Fin k → AdjointDefectEntry k)
    (R : ProfileShapeEntry k) (Z : AdjointShapeEntry k) (O : OffsetExpansionEntry k) :
    let d := PotentialEntry.withPinData s w.val D mesh
    let p := PotentialEntry.decode s w.val D.azimuthOrder
    let r := PotentialEntry.withPotentials p rows
    AdjointEntryLinks d R Z O r →
    (∀ j ∈ d.cert.adjointSet, RowChecks w.val m d.cert j (r j)) →
    (∀ i ∈ d.cert.adjointSetᶜ, d.cert.scale i ≠ 0) →
    (∀ j ∈ d.cert.adjointSet, ∀ i, coordRadius d.cert i ≤ (r j).coordBound i) →
    PotentialEntriesBounded d p r ∧ ∀ j ∈ d.cert.adjointSet, AdjointDefectBounded d.cert j (r j) := by
  intro d p r links checks scale coords
  exact ⟨PotentialEntry.potentialEntriesBounded_of_witness regularity s w D mesh active rows,
    adjoint_defects links checks scale coords⟩

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
