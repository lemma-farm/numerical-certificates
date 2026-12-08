import Certificate.ChargedCoverReplay
import Translation.ModeCoverData
import Translation.ModeCoverLower
import Auxiliary.FarFieldValues
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.ChargedCoverReplay

open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CertCell.TailBand
open ModeCover ModeCoverLabels
open private plane scalarLiteral budgetUpper from Certificate.ChargedCoverReplay
open private withVars from NumericalCertificates.DSL
open private sumPositions from NumericalCertificates.Real
noncomputable section

def query (w : Tensor P) (seed : Tensor (Vec k)) (p : Plane) (ε : ℝ) :
    Tuple Tensor (Inputs P k) :=
  .cons w (.cons seed (FarField.planeTests ε p))

def coefficientArgs (c : PointCoef) := scalarArgs [c.hess,c.curlGrad,c.curl,c.grad,c.vel,c.cross]

def chargeArgs (ec : EntryCharges) (p : Plane) :=
  scalarArgs [ec.stretchConst,ec.strain p,ec.meanGrad p,ec.waveGrad p,ec.length p,
    ec.curlCharge p,ec.gradCharge p,ec.velCharge p]

theorem azimuthNat_eq (s : Layout nE nM) (b : s.Bucket) :
    (azimuthNat s b : ℝ) = s.azimuthLow b := by
  rcases b with ι | b
  · simp [azimuthNat, Layout.azimuthLow]
  · cases b <;> rfl

private theorem scalarLiteral_eval (n : ℕ) (args : Tuple Tensor T) :
    (scalarLiteral T n).eval args = scalarArgs [(n : ℝ)] := by
  unfold scalarLiteral
  simp only [TensorMap.eval, Step.eval]
  congr 1

private theorem budgetUpper_eval (s : Layout nE nM) (b : s.Bucket) (A : FarEntry nE nM)
    (xs : Tuple Tensor T) : (budgetUpper A.shape (azimuthNat s b)).eval xs =
      scalarArgs [A.inverseSquareUpper s b] := by
  unfold FarEntry.inverseSquareUpper
  generalize A.shape = shape
  cases shape
  · let n := azimuthNat s b
    have natGap : ((n-1 : ℕ) : ℝ) = max ((n : ℝ)-1) 0 := by
      cases n with
      | zero => norm_num
      | succ n =>
        have le : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        simp [Nat.cast_succ, le]
    have value : (1/4 : ℝ) + ((((n-1 : ℕ) : ℤ) : ℝ) ^ 2) =
        rayInverseSquareConst (s.azimuthLow b) := by
      simp only [Int.cast_natCast, rayInverseSquareConst, natGap, n, azimuthNat_eq]
    simp only [budgetUpper,TensorMap.eval,Step.eval,selectTensors,withVars,sumPositions,Tuple.get]
    change (Tuple.cons (fun _ => (1/4 : ℝ) + ((((n-1 : ℕ) : ℤ) : ℝ)^2)) Tuple.nil : Tuple Tensor [R0]) =
      scalarArgs [rayInverseSquareConst (s.azimuthLow b)]
    exact congrArg (fun x : ℝ => (Tuple.cons (fun _ => x) .nil : Tuple Tensor [R0])) value
  · exact scalarLiteral_eval 2 xs

abbrev Passes (c : Certificate P Q) (w : Tensor P) :=
  ∀ xs, c.premise.Mem w xs → c.conclusion.Mem w xs

private theorem pointArgs_eval (w : Tensor P) (seed : Tensor (Vec k)) (p : Plane) (ε : ℝ)
    (coef : TensorMap (Inputs P k) Coefficients) (charges : TensorMap [P,R0,R0] Charges)
    (shift : TensorMap [P,R0,R0] [R0]) (n : ℕ) (a : PointCoef) (ec : EntryCharges) (d : ℝ)
    (hc : coef.eval (query w seed p ε) = coefficientArgs a)
    (he : charges.eval (FarField.planeInput w p) = chargeArgs ec p)
    (hd : shift.eval (FarField.planeInput w p) = scalarArgs [d]) :
    (pointArgsMap n coef charges shift).eval (query w seed p ε) = chargedPointArgs a ec p n d ε := by
  simp only [pointArgsMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, scalarLiteral_eval, hc]
  change ((coefficientArgs a).append (charges.eval (FarField.planeInput w p))).append
    ((scalarArgs [n,p.1]).append ((shift.eval (FarField.planeInput w p)).append (scalarArgs [ε]))) = _
  rw [he, hd]
  rfl

private theorem rayArgs_eval (w : Tensor P) (seed : Tensor (Vec k)) (p : Plane) (ε : ℝ)
    (coef : TensorMap (Inputs P k) Coefficients) (charges : TensorMap [P,R0,R0] Charges)
    (bounds : TensorMap [P] [R0,R0,R0]) (n : ℕ) (a : PointCoef) (ec : EntryCharges) (g v c : ℝ)
    (hc : coef.eval (query w seed p ε) = coefficientArgs a)
    (he : charges.eval (FarField.planeInput w p) = chargeArgs ec p)
    (hb : bounds.eval (.cons w .nil) = scalarArgs [g,v,c]) :
    (rayArgsMap n coef charges bounds).eval (query w seed p ε) = chargedExteriorArgs a ec p n g v c ε := by
  simp only [rayArgsMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, scalarLiteral_eval, hc]
  change ((coefficientArgs a).append (charges.eval (FarField.planeInput w p))).append
    ((scalarArgs [n,p.1,p.2]).append ((bounds.eval (.cons w .nil)).append (scalarArgs [ε]))) = _
  rw [he, hb]
  rfl

set_option maxHeartbeats 800000 in
/-- A checked lower sample suffices for the exact charged point test. -/
theorem point_of_passes (w : Tensor P) (seed : Tensor (Vec k)) (p : Plane)
    (coef : TensorMap (Inputs P k) Coefficients) (charges : TensorMap [P,R0,R0] Charges)
    (shift : TensorMap [P,R0,R0] [R0]) (g : Region P FarField.PlaneTests)
    (n : ℕ) (a b : PointCoef) (ec : EntryCharges) (d : ℝ)
    (hc : ∀ ε > 0, coef.eval (query w seed p ε) = coefficientArgs a)
    (he : charges.eval (FarField.planeInput w p) = chargeArgs ec p)
    (hd : shift.eval (FarField.planeInput w p) = scalarArgs [d])
    (admit : ∀ ε > 0, g.Mem w (FarField.planeTests ε p))
    (lower : PointLE a b) (pass : Passes (pointCertificate n g coef charges shift) w) :
    (b.charged ec p).PassesTest n p.1 d := by
  apply (lower.charged ec p).passesTest
  apply (chargedPoint_iff a ec p n d).1
  intro ε hp
  have guard := (ModeCoverData.withSeed_mem g w seed ε p).2 (admit ε hp)
  have pos := checked_positive (shapes := [[],[],[],[],[]]) (ModeCoverData.withSeed k g)
    (pointArgsMap n coef charges shift) chargedPointTest ⟨w,pass⟩
    (.cons seed (FarField.planeTests ε p)) guard
  change allPositive [[],[],[],[],[]] (chargedPointTest.eval
    ((pointArgsMap n coef charges shift).eval (query w seed p ε))) at pos
  rwa [pointArgs_eval w seed p ε coef charges shift n a ec d (hc ε hp) he hd] at pos

set_option maxHeartbeats 800000 in
theorem ray_of_passes (w : Tensor P) (seed : Tensor (Vec k)) (p : Plane)
    (coef : TensorMap (Inputs P k) Coefficients) (charges : TensorMap [P,R0,R0] Charges)
    (bounds : TensorMap [P] [R0,R0,R0]) (g : Region P FarField.PlaneTests)
    (n : ℕ) (a b : PointCoef) (ec : EntryCharges) (grad vel cross : ℝ)
    (hc : ∀ ε > 0, coef.eval (query w seed p ε) = coefficientArgs a)
    (he : charges.eval (FarField.planeInput w p) = chargeArgs ec p)
    (hb : bounds.eval (.cons w .nil) = scalarArgs [grad,vel,cross])
    (admit : ∀ ε > 0, g.Mem w (FarField.planeTests ε p))
    (lower : PointLE a b) (pass : Passes (rayCertificate n g coef charges bounds) w) :
    let b := b.charged ec p
    0 ≤ b.hess ∧ grad ≤ b.gradFloor n p.1 ∧ planeRadius p^2*max (-b.vel) 0 ≤ vel ∧
      planeRadius p*b.cross ≤ cross := by
  apply (lower.charged ec p).exterior n p grad vel cross
  apply (chargedExterior_iff a ec p n grad vel cross).1
  intro ε hp
  have guard := (ModeCoverData.withSeed_mem g w seed ε p).2 (admit ε hp)
  have pos := checked_positive (shapes := [[],[],[],[]]) (ModeCoverData.withSeed k g)
    (rayArgsMap n coef charges bounds) chargedExteriorPoint ⟨w,pass⟩
    (.cons seed (FarField.planeTests ε p)) guard
  change allPositive [[],[],[],[]] (chargedExteriorPoint.eval
    ((rayArgsMap n coef charges bounds).eval (query w seed p ε))) at pos
  rwa [rayArgs_eval w seed p ε coef charges bounds n a ec grad vel cross (hc ε hp) he hb] at pos

set_option maxHeartbeats 800000 in
theorem budget_of_passes (w : Tensor P) (s : Layout nE nM) (b : s.Bucket) (A : FarEntry nE nM)
    (invSq : TensorMap [P] [R0]) (bounds : TensorMap [P] [R0,R0,R0])
    (hi : invSq.eval (.cons w .nil) = scalarArgs [A.inverseSquare])
    (hb : bounds.eval (.cons w .nil) = scalarArgs [A.gradient,A.velocity,A.cross])
    (pass : Passes (budgetCertificate A.shape (azimuthNat s b) invSq bounds) w) :
    0 ≤ A.velocity ∧ 0 ≤ A.cross ∧ A.inverseSquare ≤ A.inverseSquareUpper s b ∧
      A.velocity/A.inverseSquare + A.cross/Real.sqrt A.inverseSquare ≤ A.gradient ∧
      0 < A.inverseSquare := by
  apply (exteriorBudget_iff A.inverseSquare A.gradient A.velocity (A.inverseSquareUpper s b) A.cross).1
  intro ε hp
  have hdom : (ExteriorCoverData.slackRegion P).Mem w (scalarArgs [ε]) :=
    (args_positive [ε]).2 (by simpa using hp)
  have h := checked_positive (shapes := [[],[],[],[],[]]) (ExteriorCoverData.slackRegion P)
    (budgetArgsMap A.shape (azimuthNat s b) invSq bounds) exteriorBudget ⟨w,pass⟩
    (scalarArgs [ε]) hdom
  change allPositive [[],[],[],[],[]] (exteriorBudget.eval
    ((budgetArgsMap A.shape (azimuthNat s b) invSq bounds).eval (.cons w (scalarArgs [ε])))) at h
  simp only [budgetArgsMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, budgetUpper_eval] at h
  have head : (TensorMap.ret (.cons .here .nil) : TensorMap [P,R0] [P]).eval
      (.cons w (scalarArgs [ε])) = .cons w .nil := rfl
  rw [head, hi, hb] at h
  exact h

end
end AlpogeBuckmaster.Translation.ChargedCoverReplay
