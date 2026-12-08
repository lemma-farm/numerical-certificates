import Translation.PairSurrogatePackedTables
import Translation.PairSurrogatePackedActuator
import Translation.PairSurrogateNativeColumns

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode TensorMap
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open AssemblyGamma CellCalculusRecord
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {l : FiniteLayout P s k}

def PackedLayout.radiusAt (a : PackedLayout l) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) : ℝ :=
  scalar (a.radius (localIndex w D same K)) w

def PackedLayout.curvatureAt (a : PackedLayout l) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (i : Fin k) (ι : Label) : ℝ :=
  if h : ι ∈ l.pairLabels then scalar (a.curvature (localIndex w D same K) i ⟨ι,h⟩) w else 0

private theorem activeLabels (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) : (l.decodeWithPins w D same).pairLabels = l.pairLabels :=
  (l.decodeWithPins_matches w D same).2.labels.symm

@[simp] theorem PackedLayout.slackIndex_eq (a : PackedLayout l) (K : Fin n)
    (j : Fin (l.slackCount K)) : a.slackIndex K (l.slackLabel K j) = some j := by
  classical
  let h : ∃ x, l.slackLabel K x = l.slackLabel K j := ⟨j,rfl⟩
  rw [PackedLayout.slackIndex, dite_eq_left h]
  exact congrArg some ((l.slackLabel K).injective (Classical.choose_spec h))

set_option maxHeartbeats 1000000 in
private theorem packed_secant (a : PackedLayout l) (D : CellLayerData k C nE nM)
    (w : (a.certificate D.azimuthOrder).witness) (same : l.toLayout.mesh w.val = D.mesh)
    (F : GivenShapeEntry k) (modal : a.ModalFacts w.val F)
    (field : ∀ i, D.cert.actuator i = (ActuatorSupport.withActuators a.actuators w.val D F).cert.actuator i)
    (K : Fin D.mesh.count) (i : Fin k) (ι : l.pairLabels) (E : Poly)
    (hE : ∀ p, polyTensorAt (read (a.errorColumn (localIndex w.val D same K) i ι) w.val) p 0 = atPoint p E) :
    let Q := l.withCharges w.val D same
    let sampler := a.sampler Q F w modal field
    let A := l.profiles w.val Q same
    SecantChecks sampler A K i ι.1 E (a.radiusAt w.val D same K) (a.curvatureAt w.val D same K i ι.1) := by
  intro Q sampler A
  let j := localIndex w.val D same K
  let target := (l.pairCoefficients j).pipeMaps
    (targetSlice _ _ _ (Fintype.equivFin l.pairLabels ι) (finSumFinEquiv (.inl i : Weight k)))
  rw [PackedLayout.curvatureAt, dite_eq_left ι.2]
  refine secantChecks_of_projection (a.tests D.azimuthOrder) w sampler A K i ι.1 E
    (a.actuators.field i) target (a.errorColumn j i ι) (a.walls j)
    (a.radius j) (a.curvature j i ι) (a.row_mem D.azimuthOrder j i ι) ?_ rfl ?_ hE
  · rw [a.walls_eq]
    exact mesh_box_at same K
  · unfold target read
    rw [pipeMaps_eval, read_eval (l.pairCoefficients j)]
    exact congrArg (fun q : Tuple Tensor [PolynomialCoefficients 9 l.pairDegree] => q.get .here)
      (target_from_profiles A K i ι)

set_option maxHeartbeats 1000000 in
theorem PackedLayout.checks (a : PackedLayout l) (D : CellLayerData k C nE nM)
    (w : (a.certificate D.azimuthOrder).witness) (same : l.toLayout.mesh w.val = D.mesh)
    (F : GivenShapeEntry k) (modal : a.ModalFacts w.val F)
    (field : ∀ i, D.cert.actuator i = (ActuatorSupport.withActuators a.actuators w.val D F).cert.actuator i)
    (X : Instance.InstanceData k C nE nM) (mesh : IsCellMesh D.mesh)
    (support : SupportChecks X.actuatorModes (l.decodeWithPins w.val D same)) :
    let Q := l.withCharges w.val D same
    let sampler := a.sampler Q F w modal field
    let A := l.profiles w.val Q same
    Checks sampler A (a.tables w.val D same) X.actuatorModes
      (a.radiusAt w.val D same) (a.curvatureAt w.val D same) (scalar a.global w.val) := by
  intro Q sampler A
  let R := l.decodeWithPins w.val D same
  refine ⟨support, fun K => a.radius_pos w _, ?_, ?_, a.budget_checks D w same mesh⟩
  · intro K i ι hi off
    let j := localIndex w.val D same K
    have hι : ι ∈ l.pairLabels := activeLabels w.val D same ▸ hi
    let mode : l.pairLabels := ⟨ι,hι⟩
    have inactive : a.slackIndex j mode = none := by
      unfold PackedLayout.slackIndex
      split
      · rename_i h
        obtain ⟨r,hr⟩ := h
        have eq : (slackEquiv w.val D same K r).1 = ι := congrArg Subtype.val hr
        exact (off (eq ▸ (slackEquiv w.val D same K r).2)).elim
      · rfl
    refine packed_secant a D w same F modal field K i mode 0 ?_
    intro p
    rw [PackedLayout.errorColumn, inactive]
    simp [read, zeroEnvelope_at]
  · intro K i ι
    let j := localIndex w.val D same K
    let r := (slackEquiv w.val D same K).symm ι
    have hr : slackEquiv w.val D same K r = ι := (slackEquiv w.val D same K).apply_symm_apply ι
    let mode : l.pairLabels := l.slackLabel j r
    have mode_eq : mode.1 = ι.1 := congrArg Subtype.val hr
    let E := (a.tables w.val D same).polynomial K (slackEquiv w.val D same K r) i
    have hE p : polyTensorAt (read (a.errorColumn j i mode) w.val) p 0 = atPoint p E := by
      rw [PackedLayout.errorColumn]
      change polyTensorAt (read ((a.slackIndex j (l.slackLabel j r)).elim _ _) w.val) p 0 = _
      rw [a.slackIndex_eq]
      exact (congrArg (atPoint p) (a.polynomial_eq w.val D same K r i)).symm
    simpa only [E, hr, mode_eq] using packed_secant a D w same F modal field K i mode E hE

/-- The surrogate conclusion, indexed by the cell record that supplies its budgets. -/
def RecordBudget (l : FiniteLayout P s k) (D : CellLayerData k C nE nM)
    (w : Tensor P) (same : l.toLayout.mesh w = D.mesh) (X : Instance.InstanceData k C nE nM) (e : ℝ) : Prop :=
  let Q := l.withCharges w D same
  let R := l.decodeWithPins w D same
  ∃ ePair : Fin Q.mesh.count → ℝ, InstancePair.IsPairSurrogate Q R X.actuatorModes ePair ∧
    (∑ K, R.kappaCost K) + ∑ K, ePair K ≤ e

set_option maxHeartbeats 1000000 in
/-- Project the actual cell-surrogate hypothesis from one passing packed
candidate and the physical Fourier identities of its canonical actuators. -/
theorem PackedLayout.budget_on_record (a : PackedLayout l) (D : CellLayerData k C nE nM)
    (w : (a.certificate D.azimuthOrder).witness) (same : l.toLayout.mesh w.val = D.mesh)
    (F : GivenShapeEntry k) (modal : a.ModalFacts w.val F)
    (field : ∀ i, D.cert.actuator i = (ActuatorSupport.withActuators a.actuators w.val D F).cert.actuator i)
    (X : Instance.InstanceData k C nE nM) (N : CoerciveNumbers)
    (global : N.globalError = scalar a.global w.val)
    (pin : Instance.IsPinInstance (l.withCharges w.val D same)) (order : D.azimuthOrder ≠ 0)
    (cell : CellCalculus.CellCalculusConditions (l.withCharges w.val D same) (l.decode w.val D same))
    (support : SupportChecks X.actuatorModes (l.decodeWithPins w.val D same)) :
    RecordBudget l D w.val same X N.globalError := by
  let Q := l.withCharges w.val D same
  have check := a.checks D w same F modal field X pin.mesh_valid support
  exact PairSurrogate.budget_on_record l w.val D same X N pin order cell
    (a.actuatorModes w.val Q F modal field) (a.sampler Q F w modal field) (a.tables w.val D same)
    (a.radiusAt w.val D same) (a.curvatureAt w.val D same) (a.slack_checks w) (global.symm ▸ check)

/-- Reindex a packed witness when the physical record has the prescribed azimuth order. -/
theorem PackedLayout.budget_with_order (a : PackedLayout l) (D : CellLayerData k C nE nM)
    (m : ℕ) (w : (a.certificate m).witness) (same : l.toLayout.mesh w.val = D.mesh)
    (F : GivenShapeEntry k) (modal : a.ModalFacts w.val F)
    (field : ∀ i, D.cert.actuator i = (ActuatorSupport.withActuators a.actuators w.val D F).cert.actuator i)
    (X : Instance.InstanceData k C nE nM) (N : CoerciveNumbers)
    (global : N.globalError = scalar a.global w.val)
    (pin : Instance.IsPinInstance (l.withCharges w.val D same))
    (order : D.azimuthOrder = m) (nonzero : m ≠ 0)
    (cell : CellCalculus.CellCalculusConditions (l.withCharges w.val D same) (l.decode w.val D same))
    (support : SupportChecks X.actuatorModes (l.decodeWithPins w.val D same)) :
    RecordBudget l D w.val same X N.globalError := by
  subst m
  exact a.budget_on_record D w same F modal field X N global pin nonzero cell support

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
