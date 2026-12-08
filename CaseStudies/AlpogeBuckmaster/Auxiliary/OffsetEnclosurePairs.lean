import Certificate.OffsetEnclosurePairs
import Translation.OffsetEnclosurePacked
import Auxiliary.Displacement
import Auxiliary.StiffNorm

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown
open InstantiationCandidate (Layout)
open ShiftEnclosure (vectorTensor)
open private ballProjection ballScale unitTime frameTable multiplierRow frameDot frameMultiplier from Certificate.OffsetEnclosurePairs
open private gate gate_eq from Auxiliary.StiffNorm
open private dataMap from Certificate.AppendBlock
open private dataMap_eval from Auxiliary.OffsetEnclosureCandidate
open private one from Translation.AppendBlock
noncomputable section

def pairingPolynomial (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (j : Fin (count s))
    (a : Coefficient (count s)) : Tensor (CellIntegral.Coeff m) :=
  (ShiftEnclosure.slice (.here : Slot [Block s m] _) (pairingOffset m j a+3)).eval (.cons (packedBlock s m w) .nil)

theorem pairingRow_eval (s : Layout n) (m : ℕ) (j : Fin (count s)) (a : Coefficient (count s))
    (w : Tensor (Data s m)) (ε t : ℝ) (q : Fin (count s) → ℝ) (y : Space) :
    (pairingRow s m j a).eval (sampled s m w ε t q y) =
      .cons (pairingPolynomial s m w j a) (.cons (scalar (pairingValue s m w j a 0))
        (.cons (scalar (pairingValue s m w j a 1)) (.cons (scalar (pairingValue s m w j a 2)) .nil))) := by
  let env := sampled s m w ε t q y
  let read : ℕ → Tensor R0 := fun c =>
    (ShiftEnclosure.readAt (.next .here : Slot (Sample s m) (Block s m)) (pairingOffset m j a+c)).eval env
  have same (c : ℕ) : read c = scalar (pairingValue s m w j a c) := by
    funext o
    have step := ShiftEnclosure.readAt_eval (.next .here : Slot (Sample s m) (Block s m))
      (pairingOffset m j a+c) env o
    change read c o = ShiftEnclosure.packedEntry (packedBlock s m w) 0 (pairingOffset m j a+c) at step
    simpa only [ShiftEnclosure.packedEntry, Nat.zero_add, scalar, pairingValue, Nat.add_assoc] using step
  change Tuple.cons (pairingPolynomial s m w j a) (.cons (read 0) (.cons (read 1) (.cons (read 2) .nil))) = _
  rw [same, same, same]

theorem pairingGeometry_eval (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (ε t : ℝ)
    (q : Fin (count s) → ℝ) (y : Space) :
    (pairingGeometry s m).eval (sampled s m w ε t q y) =
      .cons (scalar (profile s (baseData s m w)).matchRadius) (.cons (scalar t) (.cons (scalar ε) .nil)) := by
  rw [pairingGeometry, TensorMap.pairMaps_eval]
  rw [show (dataMap (radiusInput s) (SampleTests s m)).eval (sampled s m w ε t q y) =
    (radiusInput s).eval (.cons (baseData s m w) .nil) from dataMap_eval _ _ _, radiusInput_eval]
  rfl

private theorem ballProjection_of_mem (r : ℝ) (y : Space) (hr : 0 < r) (hy : ‖y‖ ≤ r) :
    (ballProjection.eval (.cons (scalar r) (.cons (vectorTensor y) .nil))) = .cons (vectorTensor y) .nil := by
  let env : Tuple Tensor [R0, Vec 3] := .cons (scalar r) (.cons (vectorTensor y) .nil)
  let sq := (ShiftEnclosure.normSq (.next .here)).eval env
  let scale := (ballScale (.next .here) .here).eval (.cons sq env)
  have square (o : Coord []) : sq o = ‖y‖ ^ 2 :=
    ShiftEnclosure.normSq_eval (.next .here) env y (fun _ => rfl) o
  have normalized (o : Coord []) : scale o = 1 := by
    change (∑ _ : Coord [], ∑ v : Coord [], r /
      ((r+Real.sqrt (sq v)+Real.sqrt ((r-Real.sqrt (sq v))^2))/((2:ℤ):ℝ))) = _
    simp only [square, Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hy), Int.cast_ofNat]
    simp [Coord, hr.ne']
  change (ballProjection.eval env) = _
  rw [one (ballProjection.eval env)]
  congr 1
  funext u
  let j : Fin 3 := u 0
  have eta : vecCoord j = u := by funext i; exact Fin.cases rfl (fun p => Fin.elim0 p) i
  rw [← eta]
  change (∑ o : Coord [], ∑ v : Coord [3], scale o * y (v 0) * gate j (v 0)) = y j
  simp_rw [sumVector]
  change (∑ o : Coord [], ∑ i : Fin 3, scale o * y i * gate j i) = _
  simp [Coord, normalized, gate_eq, mul_ite]

theorem ballSample_of_mem (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (ε t : ℝ)
    (q : Fin (count s) → ℝ) (y : Space)
    (hr : 0 < (profile s (baseData s m w)).matchRadius)
    (hy : ‖y‖ ≤ (profile s (baseData s m w)).matchRadius) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (ballSample s m).eval (sampled s m w ε t q y) = sampled s m w ε t q y := by
  rw [ballSample, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  rw [show (dataMap (radiusInput s) (SampleTests s m)).eval (sampled s m w ε t q y) =
    (radiusInput s).eval (.cons (baseData s m w) .nil) from dataMap_eval _ _ _, radiusInput_eval]
  erw [ballProjection_of_mem _ y hr hy]
  let x := sampled s m w ε t q y
  let pick : Slot (Sample s m) R0 := .next (.next (.next (.next .here)))
  have time : (unitTime pick).eval x = scalar t := by
    funext o
    change (∑ _ : Coord [], (Real.sqrt (t ^ 2) - Real.sqrt ((t-1)^2) + 1) / 2) = t
    simp [Coord, Real.sqrt_sq_eq_abs, abs_of_nonneg ht0, abs_of_nonpos (sub_nonpos.mpr ht1)]
    ring
  change (Tuple.cons (baseData s m w) (.cons (packedBlock s m w) (.cons (scalar ε)
    (.cons (fun u : Coord [count s] => q (u 0)) (.cons ((unitTime pick).eval x) (.cons (vectorTensor y) .nil))))) :
      Tuple Tensor (Sample s m)) = _
  rw [time]
  rfl

private theorem frameDot_eval (f : Tensor (Mat k k)) (u : Tensor (Vec k)) (j : Fin k) (o : Coord []) :
    ((frameDot k j).eval (.cons f (.cons u .nil))).get .here o =
      ∑ i, f (pairCoord i j) * u (vecCoord i) := by
  change (∑ x : Coord [k,k], ∑ y : Coord [k], gate (x 1) j * f x * u y *
    gate (x 0) (y 0)) = _
  simp_rw [sumMatrix, sumVector]
  change (∑ i : Fin k, ∑ l : Fin k, ∑ h : Fin k,
    gate l j * f (pairCoord i l) * u (vecCoord h) * gate i h) = _
  simp [gate_eq, mul_ite, ite_mul]

def sampledFrame (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    Tensor (Mat (count s) (count s)) :=
  Frame.decode (ShiftEnclosure.planes (shiftLayout s) (PotentialEntry.read (shiftInput s) w)) 0

private def multiplierSlice (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) (off : ℕ) :
    Tensor (Vec (count s)) :=
  (ShiftEnclosure.slice (.here : Slot [AdjointLinks.Coefficients (count s)] _) off).eval
    (.cons (ReductionCandidate.links s w) .nil)

private theorem frameTable_eval (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    (frameTable s).eval (.cons w .nil) = .cons (sampledFrame s w) .nil := by
  rw [frameTable, TensorMap.pipeMaps_eval, one ((shiftInput s).eval (.cons w .nil))]
  rfl

private theorem multiplierRow_eval (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) (off : ℕ) :
    (multiplierRow s off).eval (.cons w .nil) = .cons (multiplierSlice s w off) .nil := by
  unfold multiplierRow
  erw [TensorMap.pipeMaps_eval,
    one ((AppendBlock.suffixMap (ReductionCandidate.width s) (ReductionCandidate.linksWidth s)).eval (.cons w .nil))]
  rfl

private theorem frameMultiplier_eval (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (j : Fin (count s))
    (off : ℕ) (ε t : ℝ) (q : Fin (count s) → ℝ) (y : Space) (o : Coord []) :
    ((frameMultiplier s m j off).eval (sampled s m w ε t q y)).get .here o =
      ∑ i, sampledFrame s (baseData s m w) (pairCoord i j) * multiplierSlice s (baseData s m w) off (vecCoord i) := by
  unfold frameMultiplier
  erw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval]
  change ((frameDot (count s) j).eval (((frameTable s).pairMaps (multiplierRow s off)).eval
    (.cons (baseData s m w) .nil))).get .here o = _
  rw [TensorMap.pairMaps_eval, frameTable_eval, multiplierRow_eval]
  exact frameDot_eval _ _ j o

def frameTerm (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) (j : Fin (count s)) :
    Coefficient (count s) → ℝ
  | .centre => ∑ l, sampledFrame s w (pairCoord l j) * AdjointLinks.multCentre (ReductionCandidate.links s w) l
  | .linear i => ∑ l, sampledFrame s w (pairCoord l j) * AdjointLinks.multTangent (ReductionCandidate.links s w) i l
  | .quadratic _ _ => 0

/-- The moment comparison uses the affine multiplier read by the link decoder. -/
theorem frameCoefficient_eval (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (j : Fin (count s))
    (a : Coefficient (count s)) (ε t : ℝ) (q : Fin (count s) → ℝ) (y : Space) (o : Coord []) :
    ((frameCoefficient s m j a).eval (sampled s m w ε t q y)).get .here o =
      frameTerm s (baseData s m w) j a := by
  have entry (off : ℕ) (ok : off+count s ≤ ReductionCandidate.linksWidth s) (l : Fin (count s)) :
      multiplierSlice s (baseData s m w) off (vecCoord l) =
        ShiftEnclosure.packedEntry (ReductionCandidate.links s (baseData s m w)) off l.val :=
    ShiftEnclosure.slice_packedEntry (.here : Slot [AdjointLinks.Coefficients (count s)] _) _ off ok l
  cases a with
  | centre =>
    rw [frameCoefficient, frameMultiplier_eval, frameTerm]
    apply Finset.sum_congr rfl
    intro l _
    have fit : 0 + count s ≤ ReductionCandidate.linksWidth s := by
      change 0 + count s ≤ count s + count s*count s + count s*count s
      omega
    rw [entry 0 fit]
    rfl
  | linear i =>
    rw [frameCoefficient, frameMultiplier_eval, frameTerm]
    have hmul := Nat.mul_le_mul_right (count s) (Nat.succ_le_of_lt i.isLt)
    have fit : count s + i.val*count s + count s ≤ ReductionCandidate.linksWidth s := by
      rw [Nat.succ_mul] at hmul
      change count s + i.val*count s + count s ≤ count s + count s*count s + count s*count s
      omega
    apply Finset.sum_congr rfl
    intro l _
    rw [entry _ fit]
    simp only [AdjointLinks.multTangent, ShiftEnclosure.packedEntry, Nat.add_assoc]
  | quadratic i l => rfl

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
