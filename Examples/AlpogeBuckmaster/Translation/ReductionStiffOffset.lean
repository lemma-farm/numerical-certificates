import Certificate.ReductionStiffOffset
import Translation.ReductionAdjoint
import Auxiliary.OffsetParameters

namespace AlpogeBuckmaster.Translation.ReductionStiffOffset
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem CertReduction
open InstantiationCandidate (Layout)
open ShiftEnclosure (packedEntry)
open private dataMap from Certificate.AppendBlock
open private inputRefs from NumericalCertificates.DSL
open private one baseArgs_eval pull_mem select_all from Translation.AppendBlock
open private vec_repr scale_fits from Auxiliary.ShiftDomain
open private shiftInput_eval from Translation.CellConstants
noncomputable section

private theorem tangent_eval {p : ℕ} (c : Slot Γ (AdjointLinks.Coefficients p))
    (env : Tuple Tensor Γ) (u : Coord [p,p]) :
    (tangent c).eval env u = AdjointLinks.multTangent (env.get c) (u 0) (u 1) := by
  change (∑ h : Coord [AdjointLinks.coefficientWidth p],
    (((if (h 0).val - ((p : ℤ) + ((u 0).val * p + (u 1).val)) = 0 then 1 else 0 : ℤ) : ℝ) *
      env.get c h)) = _
  simp only [← Nat.cast_mul, ← Nat.cast_add]
  exact sum_delta_vector (env.get c) (p + ((u 0).val*p+(u 1).val))

private theorem multiplier_eval {p : ℕ} (c : Tensor (AdjointLinks.Coefficients p))
    (q : Tensor (Vec p)) (j : Fin p) :
    ((multiplier p).eval (.cons c (.cons q .nil))).get .here (vecCoord j) =
      AdjointLinks.multCentre c j + ∑ i, q (vecCoord i) * AdjointLinks.multTangent c i j := by
  let env : Tuple Tensor [AdjointLinks.Coefficients p, Vec p] := .cons c (.cons q .nil)
  have hq : (fun u => q (vecCoord (u 0))) = q := funext (vec_repr q)
  have centre : (ShiftEnclosure.slice (l := p) .here 0).eval env =
      fun u => AdjointLinks.multCentre c (u 0) := by
    funext u
    let v := (ShiftEnclosure.slice (l := p) .here 0).eval env
    change v u = _
    rw [← vec_repr v u]
    exact ShiftEnclosure.slice_packedEntry .here env 0 (by
      change 0+p ≤ p+p*p+p*p
      omega) (u 0)
  have args : (multiplierArgs p).eval env =
      Offset.affineArguments (fun i => q (vecCoord i)) 0 (fun _ => 0)
        (AdjointLinks.multCentre c) (AdjointLinks.multTangent c) := by
    unfold Offset.affineArguments
    rw [hq]
    change Tuple.cons q (.cons _ (.cons _ (.cons ((ShiftEnclosure.slice .here 0).eval env)
      (.cons ((tangent .here).eval env) .nil)))) = _
    rw [centre, funext (tangent_eval .here env)]
    rfl
  rw [multiplier, TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval]
  change ((Offset.affine p).eval ((multiplierArgs p).eval env)).get (.next .here) (vecCoord j) = _
  rw [args, Offset.affine_multiplier]

private def seedArgs (s : Layout n) (w : Tensor (ShiftEnclosure.Data (shift s)))
    (c : Tensor (AdjointLinks.Coefficients (k s))) (z : Fin (k s) → ℝ) (ε : ℝ) :
    Tuple Tensor (Inputs s) :=
  .cons w (.cons c (.cons (fun u => z (u 0)) (.cons (fun _ => ε) .nil)))

private def parameter (s : Layout n) (w : Tensor (ShiftEnclosure.Data (shift s)))
    (z : Fin (k s) → ℝ) (i : Fin (k s)) : ℝ :=
  ((ShiftEnclosure.projectSeed (shift s)).eval
    (.cons w (.cons (fun u => z (u 0)) .nil))).get .here (vecCoord i)

private theorem identity_eval (xs : Tuple Tensor ts) :
    (TensorMap.ret (inputRefs ts)).eval xs = xs := select_all xs

private theorem point_eval (s : Layout n) (w : Tensor (ShiftEnclosure.Data (shift s)))
    (c : Tensor (AdjointLinks.Coefficients (k s))) (z : Fin (k s) → ℝ) (ε : ℝ) :
    (point s).eval (seedArgs s w c z ε) =
      (ShiftEnclosure.projectSeed (shift s)).eval (.cons w (.cons (fun u => z (u 0)) .nil)) := by
  rw [point, TensorMap.pipeMaps_eval]
  rfl

set_option maxHeartbeats 2000000 in
private theorem stiffArgs_eval (s : Layout n) (w : Tensor (ShiftEnclosure.Data (shift s)))
    (c : Tensor (AdjointLinks.Coefficients (k s))) (z : Fin (k s) → ℝ) (ε : ℝ) :
    (stiffArgs s).eval (seedArgs s w c z ε) =
      Parameters.stiffOffsetArguments (ShiftEnclosure.adjointFlags (shift s))
        (Frame.decode (ShiftEnclosure.planes (shift s) w) 0)
        (fun j => AdjointLinks.multCentre c j + ∑ i, parameter s w z i * AdjointLinks.multTangent c i j)
        (fun j => packedEntry w (ShiftEnclosure.offScale (shift s)) j.val)
        (parameter s w z) (packedEntry w 0 ScalarField.stiffOffset.column) ε := by
  let v := ((ShiftEnclosure.projectSeed (shift s)).eval
    (.cons w (.cons (fun u => z (u 0)) .nil))).get .here
  let t : Tuple Tensor [ShiftEnclosure.Data (shift s)] := .cons w .nil
  let scale := (ShiftEnclosure.slice (l := k s) .here (ShiftEnclosure.offScale (shift s))).eval t
  let bound := (ShiftEnclosure.readAt .here ScalarField.stiffOffset.column).eval t
  let mult := ((multiplier (k s)).eval (.cons c (.cons v .nil))).get .here
  have hs (u : Coord [k s]) : scale u = packedEntry w (ShiftEnclosure.offScale (shift s)) (u 0).val := by
    rw [← vec_repr scale u]
    exact ShiftEnclosure.slice_packedEntry .here t _ (scale_fits (shift s)) (u 0)
  have hb : bound = fun _ => packedEntry w 0 ScalarField.stiffOffset.column :=
    funext (ShiftEnclosure.readAt_eval .here ScalarField.stiffOffset.column t)
  have hq : v = fun u => parameter s w z (u 0) := (funext (vec_repr v)).symm
  have hm (u : Coord [k s]) : mult u =
      AdjointLinks.multCentre c (u 0) + ∑ i, parameter s w z i * AdjointLinks.multTangent c i (u 0) := by
    rw [← vec_repr mult u]
    exact multiplier_eval c v (u 0)
  rw [stiffArgs, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, identity_eval, point_eval]
  rw [one ((ShiftEnclosure.projectSeed (shift s)).eval _)]
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, identity_eval, TensorMap.pipeMaps_eval]
  have input : (multInput s).eval ((seedArgs s w c z ε).append (.cons v .nil)) =
      .cons c (.cons v .nil) := rfl
  rw [input, one ((multiplier (k s)).eval _)]
  change Tuple.cons (ShiftEnclosure.adjointFlags (shift s))
    (.cons (Frame.decode (ShiftEnclosure.planes (shift s) w) 0)
      (.cons mult (.cons scale (.cons v (.cons bound (.cons (fun _ => ε : Tensor R0) .nil)))))) = _
  rw [funext hm, funext hs, hb, hq]
  rfl

private def tests (s : Layout n) (z : Fin (k s) → ℝ) (ε : ℝ) :
    Tuple Tensor (ReferenceInstantiation.Tests s) :=
  .cons (fun _ => ε) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun u => z (u 0)) (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) .nil)))))))

private theorem inputs_eval (s : Layout n) (view : TensorMap [P] [ReductionCandidate.Data s])
    (w : Tensor P) (z : Fin (k s) → ℝ) (ε : ℝ) :
    (inputs s view).eval (.cons w (tests s z ε)) =
      seedArgs s (PotentialEntry.read (OffsetEnclosure.shiftInput s) (PotentialEntry.read view w))
        (ReductionCandidate.links s (PotentialEntry.read view w)) z ε := by
  simp only [inputs,dataMap,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  erw [one (view.eval _)]
  rw [one ((OffsetEnclosure.shiftInput s).eval _), one ((AppendBlock.suffixMap _ _).eval _)]
  rfl

private theorem positive_entry (a : Tuple Tensor [R0]) (h : allPositive [[]] a) :
    ∀ o, 0 < a.get .here o := by
  cases a with
  | cons val tail =>
    cases tail
    exact h.1

attribute [local irreducible] Region.Mem

/-- A checked stiff offset uses the same parameter, frame and multiplier as the
paper data. This interface also applies after appending other packed blocks. -/
theorem stiff_offset_of_checks (s : Layout n) (view : TensorMap [P] [ReductionCandidate.Data s])
    (w : Tensor P) (a : (ShiftEnclosure.certificate (shift s)).witness)
    (same : a.val = PotentialEntry.read (OffsetEnclosure.shiftInput s) (PotentialEntry.read view w))
    (pass : ∀ xs : Tuple Tensor (ReferenceInstantiation.Tests s),
      (∀ o : Coord [], 0 < xs.get .here o) → (check s view).Mem w xs)
    (d : ExtendedCertificateData (k s))
    (adjoints : d.adjointSet = ShiftEnclosure.adjoints (shift s))
    (params : d.params = (ShiftEnclosure.withParameters (shift s) a.val d).params)
    (frame : d.frame = frameMatrix (Frame.decode (ShiftEnclosure.planes (shift s) a.val) 0))
    (scale : d.scale = fun i => packedEntry a.val (ShiftEnclosure.offScale (shift s)) i.val)
    (bound : d.stiffOffset = packedEntry a.val 0 ScalarField.stiffOffset.column)
    (multiplier : ∀ q j, d.multiplier q j = AdjointLinks.multCentre
      (ReductionCandidate.links s (PotentialEntry.read view w)) j + ∑ i, q i *
        AdjointLinks.multTangent (ReductionCandidate.links s (PotentialEntry.read view w)) i j) :
    ∀ q ∈ d.params, Real.sqrt (∑ j ∈ d.adjointSetᶜ,
      (∑ i, d.frame i j * d.multiplier q i - d.scale j * q j)^2) ≤ d.stiffOffset := by
  intro q hq
  rw [params] at hq
  change q ∈ Parameters.domain (ShiftEnclosure.adjoints (shift s))
    (fun i => packedEntry a.val (ShiftEnclosure.offRadius (shift s)) i.val)
    (fun i => packedEntry a.val (ShiftEnclosure.offScale (shift s)) i.val)
    (packedEntry a.val 0 ScalarField.stiffRadius.column) at hq
  rw [← ShiftEnclosure.range_projectSeed (shift s) a] at hq
  obtain ⟨z, hz⟩ := hq
  change parameter s a.val z = q at hz
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε hε
  have h := pass (tests s z ε) (fun _ => hε)
  have result := (show ∀ o, 0 < (((check s view).residuals).eval
      (.cons w (tests s z ε))).get .here o from by
    unfold Region.Mem at h
    exact positive_entry _ h) (fun i => Fin.elim0 i)
  simp only [check, TensorMap.pipeMaps_eval, inputs_eval, ← same, stiffArgs_eval,
    Parameters.stiffOffset_eval, ShiftEnclosure.adjointSet_eq, hz] at result
  simpa only [adjoints, frame, scale, bound, multiplier, frameMatrix] using result

/-- The certificate extension retains the already checked reduction. -/
def baseWitness (s : ReductionAdjoint.Layout n) (w : (certificate s).witness) :
    (ReductionAdjoint.certificate s).witness :=
  ⟨w.val, fun xs pre => ((Region.inter_mem _ _ _ _).mp (w.property xs pre)).1⟩

theorem reductionView_read (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) :
    PotentialEntry.read (reductionView s) w = ReductionAdjoint.reductionData s w := by
  simp only [reductionView, PotentialEntry.read_pipe]
  rfl

theorem shiftInput_read (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    PotentialEntry.read (OffsetEnclosure.shiftInput s) w =
      InstantiationCandidate.shiftTable s (ReductionCandidate.core s w) := by
  simp only [OffsetEnclosure.shiftInput, OffsetEnclosure.adjointInput,
    OffsetEnclosure.instantiationInput, PotentialEntry.read_pipe]
  exact congrArg (fun t => t.get .here) (shiftInput_eval s.base.base _)

/-- Positive slack in the reduction prefix admits all seed points for the stiff test. -/
theorem check_of_witness (s : ReductionAdjoint.Layout n) (w : (certificate s).witness)
    (xs : Tuple Tensor (ReductionAdjoint.Tests s)) (hp : ∀ o : Coord [], 0 < xs.get .here o) :
    (check s.base.base (reductionView s)).Mem w.val xs := by
  have base := ReductionAdjoint.positive_premise s w.val xs hp
  have h := (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReductionAdjoint.width s)
    (b := AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)) w.val xs)).mpr base
  exact ((Region.inter_mem _ _ _ _).mp (w.property xs h)).2


/-- The common shift witness is retained by the reduction prefix. -/
def shiftWitness (s : ReductionAdjoint.Layout n) (w : (ReductionAdjoint.certificate s).witness) :
    (ShiftEnclosure.certificate (shift s.base.base)).witness :=
  FrozenEnclosureCandidate.shiftWitness s.base
    (FrozenEnclosureCandidate.potentialWitness s.base (ReductionAdjoint.baseWitness s w))

theorem shiftWitness_read (s : ReductionAdjoint.Layout n) (w : (ReductionAdjoint.certificate s).witness) :
    (shiftWitness s w).val =
      PotentialEntry.read (OffsetEnclosure.shiftInput s.base.base) (PotentialEntry.read (reductionView s) w.val) := by
  rw [reductionView_read, shiftInput_read]
  rfl

end
end AlpogeBuckmaster.Translation.ReductionStiffOffset
