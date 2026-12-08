import Translation.AdjointDefectNativeEnergyPrograms
import Translation.AdjointDefectNativeMatrixChecks
import Translation.AdjointDefectNativeLipschitz
import Translation.PinCartesian

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect AdjointDefectEnclosure
open PotentialEvaluation (cylindricalField)
open private withQuad from Translation.ReductionAdjoint

noncomputable section

attribute [local irreducible] CellMesh.certificate RowFamily.certificate
  LinkedPotentials.certificate Reduction.certificate
set_option maxHeartbeats 2200000

attribute [local irreducible] pointLipschitz pointSecantMargin PinCartesian.matrix cylindricalField phiField
  periodLIntegral

/-- The phi-gradient comparison uses the true finite differences of the
same linked phi series installed in the outer row. -/
def nativePhiEnergy (s : Reduction.Layout n width c e m) (a : Sources s P) (offsetShells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) offsetShells)])
    (j : Fin (parameters s)) (hj : j ∈ (nativePotentialLayout s).active)
    (layout : EnergyLayout P shells (parameters s)) (w : Tensor P)
    (energyPass : IncludedAt w (energyCertificate layout).premise (energyCertificate layout).conclusion)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (origin : vectorEntry (read layout.knots w) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w) i < vectorEntry (read layout.knots w) (i+1))
    (test : ∀ q σ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      (nativePointMatrixCheck layout (linkedPrefix s a) (phiField (nativePotentialLayout s) j)
        (zeroPrediction _) 1).Mem w (adjointDefectQuery q σ y h ε)) :
    let r := (entries s a offsetShells offset w).adjointDefect j
    EnergyChecks w shells (Set.univ : Set (Fin (parameters s) → ℝ))
      (fun _ σ y => matSq (fderiv ℝ (r.centrePotential.phi σ) y)) (cap layout w) := by
  intro r
  let v := nativeLinkedWitness s a w pass
  let p := LinkedPotentials.potentialWitness s.base.base v
  let e := PotentialEntry.decode (nativePotentialLayout s) p.val ProfileKey.azimuthOrder
  refine ⟨layout,energyPass,origin,ordered,rfl,?_⟩
  intro q _ σ _ y
  have link := congrFun (nativeLinkedRows s a w offsetShells offset pass) j
  have field : r.centrePotential = (e.series j).toPotentialData (e.params j) :=
    congrArg AdjointDefectEntry.centrePotential link.symm
  rw [field]
  apply phiGrad_le_of_packed_checks (nativePotentialLayout s) p ProfileKey.azimuthOrder j hj σ y
  intro h hh ε he
  have htest := nativePointMatrixCheck_pass layout (linkedPrefix s a) (phiField (nativePotentialLayout s) j)
    (zeroPrediction _) 1 w q σ y h ε (test q σ y h hh ε he)
  simpa only [show read (linkedPrefix s a) w = p.val from nativeLinkedWitness_read s a w pass,
    Nat.cast_one, div_one] using htest

private theorem installedPin (s : Reduction.Layout n width c e m) (a : Sources s P)
    (offsetShells : ℕ) (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) offsetShells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ))
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion) :
    (decodePacked s a offsetShells offset w reps).cert.pin =
      (PotentialEntry.decodePinShape (nativePotentialLayout s) (nativeLinkedWitness s a w pass).val
        ProfileKey.azimuthOrder).pinField := by
  let u := a.data w
  let B := entries s a offsetShells offset w
  let D := decodedData s a w reps B.offset
  let ct := mesh_count s a w reps B.offset
  let root := Reduction.root s u
  let t := ReductionAdjoint.baseData s.base root
  let A := ReductionAdjoint.ambientData s.base root (Reduction.ambient s u D ct)
  let A' := FrozenEnclosureCandidate.withModel s.base.base.base (FrozenEnclosureCandidate.shiftTable s.base.base t) A
  let B' := FrozenEnclosureCandidate.withModelNumbers s.base.base t (withQuad s.base root B)
  exact LinkedPotentials.pin_eq s.base.base (nativeLinkedWitness s a w pass).val reps A' ct B'

/-- A single radial envelope bounds the sum of the pin matrix roundoff
classes, while every predicted column reads the installed pin mesh. -/
theorem nativePinRound (s : Reduction.Layout n width c e m) (a : Sources s P) (offsetShells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) offsetShells)])
    (reps : Finset (ℤ × ℤ)) (j : Fin (parameters s)) (hj : j ∈ (nativePotentialLayout s).active)
    (layout : EnergyLayout P shells (parameters s)) (w : Tensor P)
    (energyPass : IncludedAt w (energyCertificate layout).premise (energyCertificate layout).conclusion)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (origin : vectorEntry (read layout.knots w) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w) i < vectorEntry (read layout.knots w) (i+1))
    (lip : Fin (parameters s) → TensorMap [P] [R0]) (wl : (nativePinLipschitz s a lip).witness) (same : wl.val = w)
    (test : ∀ (i : Fin (parameters s)) σ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      let p := nativePotentialLayout s
      (nativePointMatrixCheck layout (linkedPrefix s a) (cylindricalField (PotentialEntry.cylindrical p i)
        ProfileKey.azimuthOrder) (PinCartesian.matrix p i ProfileKey.azimuthOrder) (parameters s)).Mem w
        (adjointDefectQuery (fun _ => 0) σ y h ε))
    (capEq : cap layout w = ((entries s a offsetShells offset w).adjointDefect j).pinRound) :
    let d := (decodePacked s a offsetShells offset w reps).cert
    let r := (entries s a offsetShells offset w).adjointDefect j
    (0 ≤ r.pinRound) ∧ ∀ c : Fin (parameters s) → ℝ,
      periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y))) ≤
        ENNReal.ofReal (r.pinRound ^ 2 * ∑ l, c l ^ 2) := by
  intro d r
  let k := parameters s
  let pl := nativePotentialLayout s
  let link := nativeLinkedWitness s a w pass
  let pw := LinkedPotentials.potentialWitness s.base.base link
  let B σ y := ‖sampleVector layout w (fun _ => 0) σ y‖^2
  have density : ∀ σ y, (∑ _l : Fin k, B σ y / k) ≤ B σ y := by
    intro σ y
    by_cases h : k = 0
    · simp only [h, Nat.cast_zero, div_zero, Finset.sum_const_zero]
      exact sq_nonneg _
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h)]
  have bound := period_energy layout ⟨w,energyPass⟩ (fun _ => 0) (fun σ y => ∑ _l : Fin k, B σ y / k)
    origin ordered (fun σ _ y => density σ y)
  rw [capEq] at bound
  have pin : d.pin = (PotentialEntry.decodePinShape pl pw.val ProfileKey.azimuthOrder).pinField :=
    installedPin s a offsetShells offset w reps pass
  have pins : r.pins = (PotentialEntry.decodePinShape pl pw.val ProfileKey.azimuthOrder).pinData :=
    congrArg AdjointDefectEntry.pins (congrFun (nativeLinkedRows s a w offsetShells offset pass) j).symm
  refine ⟨capEq ▸ cap_nonneg layout ⟨w,energyPass⟩,?_⟩
  have hr := pin_round_of_packed_bound pl pw ProfileKey.azimuthOrder d r
    (fun i => PinCartesian.matrix pl i ProfileKey.azimuthOrder) (fun i σ y => ?_)
    (fun i => pinLipBound (lip i) w) (fun _ σ y => B σ y / k) bound ?_ ?_
  · simpa only [← pins] using hr
  · rw [pin]
    exact PinCartesian.matrix_eval pl pw.val i ProfileKey.azimuthOrder σ y
  · intro i σ x y ε he
    have ht := nativePinLipschitz_pass s a lip wl ⟨j,hj⟩ i σ x y ε he
    rw [same, show read (linkedPrefix s a) w = pw.val from nativeLinkedWitness_read s a w pass] at ht
    exact ht
  · intro i σ y h hh ε he
    have ht := nativePointMatrixCheck_pass layout (linkedPrefix s a)
      (cylindricalField (PotentialEntry.cylindrical pl i) ProfileKey.azimuthOrder)
      (PinCartesian.matrix pl i ProfileKey.azimuthOrder) k w (fun _ => 0) σ y h ε (test i σ y h hh ε he)
    rw [show read (linkedPrefix s a) w = pw.val from nativeLinkedWitness_read s a w pass] at ht
    exact ht

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
