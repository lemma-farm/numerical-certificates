import Auxiliary.ShiftFields
import Auxiliary.StiffNorm
import Certificate.FrozenEnclosure
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.FrozenEnclosure
open NumericalCertificates RealNode
open ShiftEnclosure (Space3 packedEntry vectorTensor displacement positions_eval normSq_eval distance_eval
  slice_packedEntry readAt_eval envelope slice readAt)
open private scalar origin radialArg sqrt_n sqrt_d squareDist vector_repr from Auxiliary.ShiftSamples
open private reference_eq referenceTensor query from Auxiliary.ShiftFields
open private gate gate_eq from Auxiliary.StiffNorm
open private withVars restrictIndex from NumericalCertificates.DSL
open private sumPositions from NumericalCertificates.Real

noncomputable section

def inputs (ε σ : ℝ) (y seed : Space3) : Tuple Tensor Tests :=
  .cons (scalar ε) (.cons (scalar σ) (.cons (vectorTensor y) (.cons (vectorTensor seed) .nil)))

/-- The shift candidate used at both reference endpoints is the prefix of this witness. -/
def shiftPrefix (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) : Tensor (ShiftEnclosure.Data s) :=
  (slice (.here : Slot [Data s] _) 0).eval (.cons w .nil)

theorem prefix_entry (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) (offset i : ℕ)
    (h : offset + i < shiftWidth s) :
    packedEntry (shiftPrefix s w) offset i = packedEntry w offset i := by
  change (if h' : offset + i < shiftWidth s then shiftPrefix s w (vecCoord ⟨offset + i,h'⟩)
    else 0) = _
  rw [dite_eq_left h]
  calc
    _ = packedEntry w 0 (offset+i) :=
      slice_packedEntry (.here : Slot [Data s] _) (.cons w .nil) 0
        (by change 0 + shiftWidth s ≤ shiftWidth s + 2 + (s.shells + 2); omega)
        (⟨offset + i, h⟩ : Fin (shiftWidth s))
    _ = _ := by simp only [packedEntry, Nat.zero_add]

private theorem reference_sample (s : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data s))
    (σ : ℝ) (y : Space3) :
    (ShiftEnclosure.referenceField s).eval (query s w (fun _ => 0) σ y) =
      .cons (vectorTensor (ShiftEnclosure.referenceAt s w σ y)) .nil := by
  rw [reference_eq]
  congr 1
  exact (vector_repr (referenceTensor s w σ y)).symm

attribute [local irreducible] ShiftEnclosure.referenceField ShiftEnclosure.referenceAt ShiftEnclosure.positions

private theorem positioned_eval (s : ShiftEnclosure.Layout) (w : Tensor (Data s))
    (ε σ : ℝ) (y seed : Space3) :
    let v := shiftPrefix s w
    let h := displacement (packedEntry v 0 (ShiftEnclosure.offStep s)) seed
    (positioned s).eval (.cons w (inputs ε σ y seed)) =
      .cons v (.cons (scalar σ) (.cons (vectorTensor y) (.cons (vectorTensor (y+h))
        (.cons (scalar ‖h‖) .nil)))) := by
  intro v h
  simp only [positioned, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  have hInput : (shiftInput s).eval (.cons w (inputs ε σ y seed)) =
      .cons v (.cons (scalar ε) (.cons (fun _ => 0) (.cons (scalar σ)
        (.cons (vectorTensor y) (.cons (vectorTensor seed) .nil))))) := rfl
  rw [hInput, positions_eval]
  rfl

private theorem evaluated_eq (s : ShiftEnclosure.Layout) (w : Tensor (Data s))
    (ε σ : ℝ) (y seed : Space3) :
    let v := shiftPrefix s w
    let h := displacement (packedEntry v 0 (ShiftEnclosure.offStep s)) seed
    let r := ShiftEnclosure.referenceAt s v σ
    (evaluated s).eval (.cons w (inputs ε σ y seed)) =
      .cons w (.cons (scalar ε) (.cons (vectorTensor (r y)) (.cons (vectorTensor (r (y+h)))
        (.cons (vectorTensor y) (.cons (vectorTensor (y+h)) (.cons (scalar ‖h‖) .nil)))))) := by
  intro v h r
  simp only [evaluated, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, positioned_eval]
  change (.cons w (.cons (scalar ε) .nil) :
    Tuple Tensor [Data s, R0]).append
      (((ShiftEnclosure.referenceField s).eval (query s v (fun _ => 0) σ y)).append
        (((ShiftEnclosure.referenceField s).eval (query s v (fun _ => 0) σ (y+h))).append
          (.cons (vectorTensor y) (.cons (vectorTensor (y+h)) (.cons (scalar ‖h‖) .nil))))) = _
  rw [reference_sample, reference_sample]
  rfl

private def localEnvelope (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) (radius : Tensor R0) : Tensor R0 :=
  let block (j : ℕ) : Tensor (Vec (s.shells+2)) := (slice (.here : Slot [Data s] _) j).eval (.cons w .nil)
  (envelope s.shells (.next .here) (.next (.next .here)) .here).eval
    (.cons radius (.cons (block (heightOffset s)) (.cons (block (ShiftEnclosure.offKnot s)) (.cons w .nil))))

def packedEnvelope (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) (r : ℝ) : ℝ :=
  localEnvelope s w (scalar r) origin

private theorem local_envelope_eval (s : ShiftEnclosure.Layout) (w : Tensor (Data s))
    (y : Space3) :
    localEnvelope s w (radialArg y) = scalar (packedEnvelope s w ‖y‖) := by
  have radial : radialArg y = scalar ‖y‖ := by
    funext i
    simp [radialArg, sqrt_n, Coord, scalar]
  rw [radial]
  funext u
  have hu : u = origin := funext fun i => Fin.elim0 i
  rw [hu]
  rfl

set_option maxHeartbeats 1200000 in
private theorem prepare_eval (s : ShiftEnclosure.Layout) (w : Tensor (Data s))
    (ε : ℝ) (f g y yh : Space3) (len : ℝ) :
    (preparePointwise s).eval
      (.cons w (.cons (scalar ε) (.cons (vectorTensor f) (.cons (vectorTensor g)
        (.cons (vectorTensor y) (.cons (vectorTensor yh) (.cons (scalar len) .nil))))))) =
      .cons (scalar (packedEnvelope s w ‖y‖)) (.cons (scalar (packedEntry w 0 (strainSlot s)))
        (.cons (scalar ε) (.cons (vectorTensor f) (.cons (vectorTensor g)
          (.cons (vectorTensor y) (.cons (vectorTensor yh) (.cons (scalar len) .nil))))))) := by
  have strain : (readAt (.here : Slot [Data s] _) (strainSlot s)).eval (.cons w .nil) =
      scalar (packedEntry w 0 (strainSlot s)) := funext (readAt_eval _ _ _)
  rw [← local_envelope_eval s w y, ← strain]
  rfl

private theorem signedDifference_eval {Γ : List TensorTy} (f g y yh : Slot Γ (Vec 3))
    (env : Tuple Tensor Γ) (v w x z : Space3)
    (hf : env.get f = vectorTensor v) (hg : env.get g = vectorTensor w)
    (hy : env.get y = vectorTensor x) (hz : env.get yh = vectorTensor z) (o : Coord []) :
    (signedDifference f g y yh).eval env o = inner ℝ (w-v) (z-x) := by
  trans ∑ a : Coord [3], ∑ b : Coord [3], ∑ c : Coord [3], ∑ d : Coord [3],
    (env.get g b - env.get f a)*(env.get yh d - env.get y c) *
      gate (a 0) (b 0) * gate (a 0) (c 0) * gate (a 0) (d 0)
  · simp only [signedDifference, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    iterate 4
      refine Finset.sum_congr rfl fun _ _ => ?_
    rfl
  · simp_rw [hf, hg, hy, hz, sumVector]
    change (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (w j-v i)*(z l-x k)*gate i j*gate i k*gate i l) = _
    simp only [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem margins_eval (bound strain ε : ℝ) (f g y yh : Space3) (len : ℝ) :
    margins.eval (.cons (scalar bound) (.cons (scalar strain) (.cons (scalar ε)
      (.cons (vectorTensor f) (.cons (vectorTensor g)
        (.cons (vectorTensor y) (.cons (vectorTensor yh) (.cons (scalar len) .nil)))))))) =
      .cons (scalar (bound*len-‖g-f‖+ε))
        (.cons (scalar (inner ℝ (g-f) (yh-y) + strain*len^2+ε)) .nil) := by
  let signed : Tensor R0 :=
    (signedDifference .here (.next .here) (.next (.next .here)) (.next (.next (.next .here)))).eval
      (.cons (vectorTensor f) (.cons (vectorTensor g) (.cons (vectorTensor y) (.cons (vectorTensor yh) .nil))))
  let secant : Tensor R0 := fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ d : Coord [], ∑ _ : Coord [],
    (bound*len-Real.sqrt (squareDist f g d)+ε)
  let stretch : Tensor R0 := fun _ => ∑ u : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (signed u + strain*len^2+ε)
  have hi (u : Coord []) : signed u = inner ℝ (g-f) (yh-y) :=
    signedDifference_eval _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl u
  have hs : secant = scalar (bound*len-‖g-f‖+ε) := by
    funext u
    simp [secant, scalar, sqrt_d, Coord]
  have ht : stretch = scalar (inner ℝ (g-f) (yh-y) + strain*len^2+ε) := by
    funext u
    simp [stretch, scalar, hi, Coord]
  rw [← hs, ← ht]
  rfl

/-- Both residuals use the decoded reference at the base and displaced points. -/
theorem pointwise_eval (s : ShiftEnclosure.Layout) (w : Tensor (Data s))
    (ε σ : ℝ) (y seed : Space3) :
    let v := shiftPrefix s w
    let h := displacement (packedEntry v 0 (ShiftEnclosure.offStep s)) seed
    let f := ShiftEnclosure.referenceAt s v σ
    (pipeMaps (evaluated s) (pointwise s)).eval (.cons w (inputs ε σ y seed)) =
      .cons (scalar (packedEnvelope s w ‖y‖ * ‖h‖ - ‖f (y+h)-f y‖ + ε))
        (.cons (scalar (inner ℝ (f (y+h)-f y) h + packedEntry w 0 (strainSlot s) * ‖h‖^2 + ε)) .nil) := by
  intro v h f
  rw [TensorMap.pipeMaps_eval, evaluated_eq, pointwise, TensorMap.pipeMaps_eval,
    prepare_eval, margins_eval, add_sub_cancel_left]

private theorem positive_pair (x : Tuple Tensor [R0, R0]) (a b : ℝ)
    (eq : x = .cons (scalar a) (.cons (scalar b) .nil)) (hp : allPositive [[], []] x) :
    0 < a ∧ 0 < b := by
  subst x
  exact ⟨hp.1 origin, hp.2.1 origin⟩

theorem sample_margins (s : ShiftEnclosure.Layout) (w : Tensor (Data s))
    (ε σ : ℝ) (y seed : Space3)
    (pass : allPositive [[], []]
      ((pipeMaps (evaluated s) (pointwise s)).eval (.cons w (inputs ε σ y seed)))) :
    let v := shiftPrefix s w
    let h := displacement (packedEntry v 0 (ShiftEnclosure.offStep s)) seed
    let f := ShiftEnclosure.referenceAt s v σ
    0 < packedEnvelope s w ‖y‖ * ‖h‖ - ‖f (y+h)-f y‖ + ε ∧
      0 < inner ℝ (f (y+h)-f y) h + packedEntry w 0 (strainSlot s) * ‖h‖^2 + ε := by
  intro v h f
  exact positive_pair
    ((pipeMaps (evaluated s) (pointwise s)).eval (.cons w (inputs ε σ y seed)))
    (packedEnvelope s w ‖y‖ * ‖h‖ - ‖f (y+h)-f y‖ + ε)
    (inner ℝ (f (y+h)-f y) h + packedEntry w 0 (strainSlot s) * ‖h‖^2 + ε)
    (pointwise_eval s w ε σ y seed) pass

end
end AlpogeBuckmaster.Translation.FrozenEnclosure
