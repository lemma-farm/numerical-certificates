import Translation.AdjointDefectNativeEnergyPrograms
import Translation.AdjointDefectNativeViews
import Translation.AdjointDefectCentreLinkedData
import Translation.AdjointDefectCentreSources
import Translation.AdjointDefectEnergyView
import Translation.AdjointDefectFluxEnergy
import Translation.AdjointDefectPinError
import Translation.AdjointDefectTime

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open Breakdown.AdjointDefect AdjointDefectEnclosure MeasureTheory
open Breakdown.CellLayerSystem
open PotentialEntry (read_pipe)
open ShiftEnclosure (vectorTensor)
open private linkedBase linkedAdjoint linkedAdjointWitness linkedAdjointWitness_eq from Translation.AdjointDefectCentreLinkedData
open private coefficientRow coefficientRow_eval from Translation.AdjointDefectNativeViews
open private energySampleView_eval from Translation.AdjointDefectEnergyView
open private forgetParameter from Translation.AdjointDefectPotential
open private scalar_tuple from Translation.AdjointDefectDensity
open private fluxQuery fluxQuery_eval from Translation.AdjointDefectFluxEnergy
open private one from Translation.AppendBlock

noncomputable section

attribute [local irreducible] CellMesh.certificate RowFamily.certificate
  LinkedPotentials.certificate Reduction.certificate
set_option maxHeartbeats 1800000
set_option maxRecDepth 2500

open private NativeQuery onDefectView linkedPinCoefficients linkedTimeDensity from Translation.AdjointDefectNativeEnergyPrograms

private theorem onDefectView_eval (view : TensorMap [P] [Q]) (f : TensorMap (NativeQuery Q k) ts)
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space) :
    (onDefectView view f).eval (sampleArgs w q σ y) = f.eval (sampleArgs (PotentialEntry.read view w) q σ y) :=
  (TensorMap.pipeMaps_eval _ _ _).trans
    (congrArg f.eval (energySampleView_eval view w _))

private theorem onNativeView_eval (s : Reduction.Layout n width c e m) (a : Sources s P)
    (w : Tensor P) (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (f : TensorMap (NativeQuery (LinkedPotentials.Data s.base.base) (parameters s)) ts)
    (q : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) :
    (onDefectView (linkedPrefix s a) f).eval (sampleArgs w q σ y) =
      f.eval (sampleArgs (nativeLinkedWitness s a w pass).val q σ y) :=
  (onDefectView_eval (linkedPrefix s a) f w q σ y).trans
    (congrArg (fun v => f.eval (sampleArgs v q σ y)) (nativeLinkedWitness_read s a w pass))

private theorem linkedPinCoefficients_eval (s : LinkedPotentials.Layout n) (w : Tensor (LinkedPotentials.Data s))
    (j : Fin (LinkedPotentials.parameters s)) :
    (linkedPinCoefficients s j).eval (.cons w .nil) =
      .cons (fun u => AdjointLinks.pinCoef (ReductionCandidate.links s.base (LinkedPotentials.baseData s w)) j (u 0)) .nil := by
  let view := (linkedBase s).pipeMaps (AppendBlock.suffixMap (ReductionCandidate.width s.base)
    (ReductionCandidate.linksWidth s.base))
  have source : PotentialEntry.read view w = ReductionCandidate.links s.base (LinkedPotentials.baseData s w) :=
    read_pipe (linkedBase s) (AppendBlock.suffixMap _ _) w
  change (view.pipeMaps (coefficientRow _ j)).eval (.cons w .nil) = _
  rw [TensorMap.pipeMaps_eval, one (view.eval (.cons w .nil))]
  change (coefficientRow _ j).eval (.cons (PotentialEntry.read view w) .nil) = _
  rw [source]
  exact coefficientRow_eval _ j

attribute [local irreducible] entries DualBounded energyCertificate nativeLinkedWitness
  linkedPrefix shapeInfoField timeDerivative

private theorem nativePotential_row (s : Reduction.Layout n width c e m) (a : Sources s P)
    (w : Tensor P) (shells : ℕ) (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (j : Fin (parameters s)) :
    let e := PotentialEntry.decode (nativePotentialLayout s) (nativeLinkedWitness s a w pass).val ProfileKey.azimuthOrder
    ((entries s a shells offset w).adjointDefect j).centrePotential = (e.series j).toPotentialData (e.params j) := by
  intro e
  exact congrArg AdjointDefectEntry.centrePotential (congrFun (nativeLinkedRows s a w shells offset pass) j).symm

private theorem sample_eq_of_tuple (layout : EnergyLayout P shells k) (w : Tensor P)
    (q : Fin k → ℝ) (σ : ℝ) (y value : Space)
    (h : layout.sample.eval (sampleArgs w q σ y) = .cons (vectorTensor value) .nil) :
    sampleVector layout w q σ y = value := by
  unfold sampleVector
  rw [h]
  rfl

def nativeThetaEnergy (s : Reduction.Layout n width c e m) (a : Sources s P) (offsetShells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) offsetShells)])
    (j : Fin (parameters s)) (hj : j ∈ (nativePotentialLayout s).active)
    (layout : EnergyLayout P shells (parameters s))
    (w : (energyCertificate (nativeThetaLayout s a j layout)).witness)
    (pass : IncludedAt (a.data w.val) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w.val) i < vectorEntry (read layout.knots w.val) (i+1)) :
    let r := (entries s a offsetShells offset w.val).adjointDefect j
    EnergyChecks w.val shells (Set.univ : Set (Fin (parameters s) → ℝ))
      (fun _ σ y => ‖r.centrePotential.theta σ y‖^2) (cap layout w.val) := by
  intro r
  let v := LinkedPotentials.potentialWitness s.base.base (nativeLinkedWitness s a w.val pass)
  refine ⟨nativeThetaLayout s a j layout,w.property,origin,ordered,rfl,?_⟩
  intro q _ σ _ y
  have eq : (nativeThetaLayout s a j layout).sample.eval (sampleArgs w.val q σ y) =
      .cons (vectorTensor (r.centrePotential.theta σ y)) .nil := by
    change (onDefectView (linkedPrefix s a) ((forgetParameter _ _).pipeMaps
      (thetaField (nativePotentialLayout s) j))).eval _ = _
    rw [onDefectView_eval, nativeLinkedWitness_read s a w.val pass, TensorMap.pipeMaps_eval]
    change (thetaField (nativePotentialLayout s) j).eval (fieldPoint v.val σ y) = _
    exact (thetaField_eval (nativePotentialLayout s) v ProfileKey.azimuthOrder j hj σ y).trans
      (congrArg (fun p : PotentialData => Tuple.cons (F := Tensor) (a := Vec 3) (vectorTensor (p.theta σ y)) .nil)
        (nativePotential_row s a w.val offsetShells offset pass j).symm)
  rw [sample_eq_of_tuple _ _ _ _ _ _ eq]

def nativeFluxEnergy (s : Reduction.Layout n width c e m) (a : Sources s P) (offsetShells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) offsetShells)])
    (j : Fin (parameters s)) (hj : j ∈ (nativePotentialLayout s).active)
    (layout : EnergyLayout P shells (parameters s))
    (w : (energyCertificate (nativeFluxLayout s a j layout)).witness)
    (pass : IncludedAt (a.data w.val) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w.val) i < vectorEntry (read layout.knots w.val) (i+1)) :
    let r := (entries s a offsetShells offset w.val).adjointDefect j
    EnergyChecks w.val shells (Set.univ : Set (Fin (parameters s) → ℝ))
      (fun _ σ y => matSq (r.centrePotential.flux σ y)) (cap layout w.val) := by
  intro r
  let v := LinkedPotentials.potentialWitness s.base.base (nativeLinkedWitness s a w.val pass)
  let f := onDefectView (linkedPrefix s a) (fluxQuery (nativePotentialLayout s) j)
  refine ⟨nativeFluxLayout s a j layout,w.property,origin,ordered,rfl,?_⟩
  intro q _ σ _ y
  have eq : f.eval (sampleArgs w.val q σ y) =
      .cons (matrixTensor (r.centrePotential.flux σ y)) .nil := by
    unfold f
    rw [onDefectView_eval, nativeLinkedWitness_read s a w.val pass]
    have hp := nativePotential_row s a w.val offsetShells offset pass j
    change _ = Tuple.cons (F := Tensor) (a := Mat 3 3)
      (matrixTensor (((entries s a offsetShells offset w.val).adjointDefect j).centrePotential.flux σ y)) .nil
    rw [hp]
    exact fluxQuery_eval (nativePotentialLayout s) v ProfileKey.azimuthOrder j hj q σ y
  exact (matrix_sample_eq layout f w.val q σ y _ eq).symm.le

private def nativeTimeField (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (j : Fin (parameters s)) : ℝ → Space → Space :=
  let av := linkedAdjointWitness s.base.base (nativeLinkedWitness s a w pass)
  let al := OffsetEnclosure.adjointLayout s.base.base.base
  shapeInfoField (AdjointShape.decode al av.val).params ((AdjointShape.decode al av.val).field j)

private theorem nativeTimeField_eq (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (j : Fin (parameters s)) :
    let av := linkedAdjointWitness s.base.base (nativeLinkedWitness s a w pass)
    let al := OffsetEnclosure.adjointLayout s.base.base.base
    nativeTimeField s a w pass j =
      shapeInfoField (AdjointShape.decode al av.val).params ((AdjointShape.decode al av.val).field j) := rfl

private theorem nativeTime_field (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (offsetShells : ℕ) (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) offsetShells)])
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (j : Fin (parameters s)) :
    ((entries s a offsetShells offset w).adjointDefect j).field =
      nativeTimeField s a w pass j := by
  exact congrArg AdjointDefectEntry.field (congrFun (nativeLinkedRows s a w offsetShells offset pass) j).symm

private theorem linkedTimeDensity_eval (s : LinkedPotentials.Layout n)
    (v : (LinkedPotentials.certificate s).witness) (j : Fin (LinkedPotentials.parameters s))
    (hj : j ∈ (LinkedPotentials.potentialLayout s).active)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs u.val)
    (q : Fin (LinkedPotentials.parameters s) → ℝ) (σ : ℝ) (y : Space) :
    let av := linkedAdjointWitness s v
    let al := OffsetEnclosure.adjointLayout s.base
    let W := shapeInfoField (AdjointShape.decode al av.val).params ((AdjointShape.decode al av.val).field j)
    (linkedTimeDensity s j).eval (sampleArgs v.val q σ y) =
      .cons (F := Tensor) (a := R0) (fun _ => ‖y‖^(2 : ℕ) * ‖timeDerivative W σ y‖^(2 : ℕ)) .nil := by
  intro av al W
  have ha : j ∈ AdjointShape.activeSet al := hj
  let d := adjointTimeDensity al j
  let ve := linkedAdjoint s
  have second := onDefectView_eval ve d v.val q σ y
  have view : PotentialEntry.read ve v.val = av.val := (linkedAdjointWitness_eq s v).symm
  have eval : d.eval (sampleArgs av.val q σ y) = .cons (fun _ => ‖y‖^2 * ‖timeDerivative W σ y‖^2) .nil :=
    scalar_tuple _ _ (adjointTimeDensity_eval al av j ha (agree _ _ (AdjointShape.fieldWitness al av j ha)) q σ y)
  change (onDefectView ve d).eval (sampleArgs v.val q σ y) = _
  rw [second, view]
  exact eval

private theorem nativeTimeDensity_eval (s : Reduction.Layout n width c e m) (a : Sources s P)
    (w : Tensor P) (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (j : Fin (parameters s)) (hj : j ∈ (nativePotentialLayout s).active)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs u.val)
    (q : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) :
    (onDefectView (linkedPrefix s a) (linkedTimeDensity s.base.base j)).eval (sampleArgs w q σ y) =
      .cons (F := Tensor) (a := R0) (fun _ => ‖y‖^2 * ‖timeDerivative (nativeTimeField s a w pass j) σ y‖^2) .nil := by
  let v := nativeLinkedWitness (n := n) (width := width) (c := c) (e := e) (m := m) (P := P)
    s a w pass
  have first := onNativeView_eval (n := n) (width := width) (c := c) (e := e) (m := m) (P := P)
    s a w pass (linkedTimeDensity s.base.base j) q σ y
  rw [first]
  exact linkedTimeDensity_eval (n := n) s.base.base v j hj agree q σ y

attribute [local irreducible] nativeTimeField

private theorem linkedTimeField_meas (s : LinkedPotentials.Layout n)
    (v : (LinkedPotentials.certificate s).witness) (j : Fin (LinkedPotentials.parameters s))
    (hj : j ∈ (LinkedPotentials.potentialLayout s).active)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs u.val) :
    let av := linkedAdjointWitness s v
    let al := OffsetEnclosure.adjointLayout s.base
    let W := shapeInfoField (AdjointShape.decode al av.val).params ((AdjointShape.decode al av.val).field j)
    AEStronglyMeasurable (Function.uncurry (timeDerivative W)) volume := by
  intro av al W
  have ha : j ∈ AdjointShape.activeSet al := hj
  exact adjointTime_measurable al av j ha (agree _ _ (AdjointShape.fieldWitness al av j ha))

private theorem nativeTimeField_meas (s : Reduction.Layout n width c e m) (a : Sources s P)
    (w : Tensor P) (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (j : Fin (parameters s)) (hj : j ∈ (nativePotentialLayout s).active)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs u.val) :
    AEStronglyMeasurable (Function.uncurry (timeDerivative (nativeTimeField s a w pass j)))
      (volume : Measure (ℝ × Space)) := by
  let v := nativeLinkedWitness (n := n) (width := width) (c := c) (e := e) (m := m) (P := P)
    s a w pass
  rw [nativeTimeField_eq (n := n) (width := width) (c := c) (e := e) (m := m) (P := P) s a w pass j]
  exact linkedTimeField_meas (n := n) s.base.base v j hj agree

theorem nativeTimeDual (s : Reduction.Layout n width c e m) (a : Sources s P) (offsetShells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) offsetShells)])
    (j : Fin (parameters s)) (hj : j ∈ (nativePotentialLayout s).active)
    (layout : EnergyLayout P shells (parameters s))
    (w : Tensor P) (energyPass : IncludedAt w
      (energyCertificate (nativeTimeLayout s a j layout)).premise
      (energyCertificate (nativeTimeLayout s a j layout)).conclusion)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (origin : vectorEntry (read layout.knots w) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w) i < vectorEntry (read layout.knots w) (i+1)) :
    let r := (entries s a offsetShells offset w).adjointDefect j
    DualBounded (timeDerivative r.field) ((2 : ℝ) * cap layout w) := by
  intro r
  let W := nativeTimeField s a w pass j
  have eqField := nativeTime_field (n := n) (width := width) (c := c) (e := e) (m := m) (P := P)
    s a w offsetShells offset pass j
  let f := onDefectView (linkedPrefix s a) (linkedTimeDensity s.base.base j)
  unfold nativeTimeLayout at energyPass
  have density (q : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) :
      ‖sampleVector (layout.withDensity f) w q σ y‖^2 = ‖y‖^2 * ‖timeDerivative W σ y‖^2 := by
    have h : f.eval (sampleArgs w q σ y) =
        .cons (F := Tensor) (a := R0) (fun _ => ‖y‖^2 * ‖timeDerivative W σ y‖^2) .nil :=
      nativeTimeDensity_eval (n := n) (width := width) (c := c) (e := e) (m := m) (P := P)
        s a w pass j hj agree q σ y
    exact density_sample_eq (P := P) (m := shells) (k := parameters s) layout f w q σ y
      (‖y‖^2 * ‖timeDerivative W σ y‖^2) h (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let E : EnergyChecks w shells (Set.univ : Set (Fin (parameters s) → ℝ))
      (fun _ σ y => ‖y‖^2 * ‖timeDerivative W σ y‖^2) (cap layout w) := {
    layout := layout.withDensity f
    pass := energyPass
    origin := origin
    ordered := ordered
    cap_eq := rfl
    density_le := fun q _ σ _ y => (density q σ y).symm.le }
  have result : DualBounded (timeDerivative W) (2 * cap layout w) := by
    have measurable := nativeTimeField_meas (n := n) (width := width) (c := c) (e := e) (m := m) (P := P)
      s a w pass j hj agree
    refine dual_of_weighted _ _ (mul_nonneg (by norm_num) E.nonneg)
      measurable ?_
    have half : (2 * cap layout w) / 2 = cap layout w := by ring
    rw [half]
    exact E.bound_const
  rw [show r.field = W from eqField]
  exact result

private theorem linkedPinErrorQuery_eval (s : LinkedPotentials.Layout n)
    (v : (LinkedPotentials.certificate s).witness) (B : ReductionEntries (LinkedPotentials.parameters s))
    (j : Fin (LinkedPotentials.parameters s))
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (w : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs w.val)
    (q : Fin (LinkedPotentials.parameters s) → ℝ) (σ : ℝ) (y : Space) :
    let r := (LinkedPotentials.reduction s v.val B).adjointDefect j
    let cb := linkedPinCoefficients s j
    let ps := LinkedPotentials.potentialLayout s
    ((forgetParameter (LinkedPotentials.Data s) (LinkedPotentials.parameters s)).pipeMaps
      (pinErrorField ps cb ProfileKey.azimuthOrder)).eval (sampleArgs v.val q σ y) =
      .cons (F := Tensor) (a := Vec 3)
        (vectorTensor (∑ l, r.pinCoef l • (r.pins.potential l σ y-r.pins.generator l σ y))) .nil := by
  intro r cb ps
  let pv := LinkedPotentials.potentialWitness s v
  let f := pinErrorField ps cb ProfileKey.azimuthOrder
  have hc : cb.eval (.cons pv.val .nil) =
      .cons (F := Tensor) (a := Vec (LinkedPotentials.parameters s)) (fun u => r.pinCoef (u 0)) .nil :=
    linkedPinCoefficients_eval (n := n) s v.val j
  rw [TensorMap.pipeMaps_eval]
  change f.eval (fieldPoint pv.val σ y) = _
  exact pinErrorField_eval ps pv cb r.pinCoef hc ProfileKey.azimuthOrder σ y
    (fun l => agree _ _ (generatorProfileWitness ps pv l))

private theorem pinErrorQuery_eval (s : Reduction.Layout n width c e m) (a : Sources s P) (offsetShells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) offsetShells)])
    (j : Fin (parameters s)) (layout : EnergyLayout P shells (parameters s)) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (q : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) :
    let r := (entries s a offsetShells offset w).adjointDefect j
    (nativePinErrorLayout s a j layout).sample.eval (sampleArgs w q σ y) =
      .cons (F := Tensor) (a := Vec 3)
        (vectorTensor (∑ l : Fin (parameters s), r.pinCoef l • (r.pins.potential l σ y-r.pins.generator l σ y))) .nil := by
  intro r
  let v := nativeLinkedWitness (n := n) (width := width) (c := c) (e := e) (m := m) (P := P)
    s a w pass
  let ps := nativePotentialLayout s
  let cb := linkedPinCoefficients s.base.base j
  have rows := nativeLinkedRows (n := n) (width := width) (c := c) (e := e) (m := m) (P := P)
    s a w offsetShells offset pass
  have row := congrFun' (α := Fin (parameters s)) (β := AdjointDefectEntry (parameters s)) rows j
  let u := pinErrorField ps cb ProfileKey.azimuthOrder
  let f := (forgetParameter (LinkedPotentials.Data s.base.base) (parameters s)).pipeMaps u
  have view := onNativeView_eval (n := n) (width := width) (c := c) (e := e) (m := m) (P := P)
    s a w pass f q σ y
  change (onDefectView (linkedPrefix s a) f).eval (sampleArgs w q σ y) = _
  rw [view]
  have eval := linkedPinErrorQuery_eval (n := n) s.base.base v (entries s a offsetShells offset w) j agree q σ y
  rw [row] at eval
  exact eval

def nativePinErrorEnergy (s : Reduction.Layout n width c e m) (a : Sources s P) (offsetShells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) offsetShells)])
    (j : Fin (parameters s)) (layout : EnergyLayout P shells (parameters s))
    (w : Tensor P) (energyPass : IncludedAt w
      (energyCertificate (nativePinErrorLayout s a j layout)).premise
      (energyCertificate (nativePinErrorLayout s a j layout)).conclusion)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (origin : vectorEntry (read layout.knots w) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w) i < vectorEntry (read layout.knots w) (i+1)) :
    let r := (entries s a offsetShells offset w).adjointDefect j
    EnergyChecks w shells (Set.univ : Set (Fin (parameters s) → ℝ))
      (fun _ σ y => ‖∑ l, r.pinCoef l • (r.pins.potential l σ y - r.pins.generator l σ y)‖^2) (cap layout w) := by
  intro r
  refine ⟨nativePinErrorLayout s a j layout,energyPass,origin,ordered,rfl,?_⟩
  intro q _ σ _ y
  rw [sample_eq_of_tuple _ _ _ _ _ _ (pinErrorQuery_eval s a offsetShells offset j layout w pass agree q σ y)]

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
