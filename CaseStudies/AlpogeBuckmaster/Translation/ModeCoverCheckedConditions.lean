import Translation.ModeCoverConditionsLower

namespace AlpogeBuckmaster.Translation.ModeCover

open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CertCell.TailBand
open ModeCoverLabels
open ChargedCoverReplay (query coefficientArgs chargeArgs azimuthNat azimuthNat_eq)
open MeasureTheory
noncomputable section

/-- Feed an arbitrary checked lower coefficient sampler to the charge
kernels, with the same seed and region for every positive slack. -/
structure LowerSamples (w : Tensor W) (D : CellLayerData k C e m)
    (Z : Set Plane) (B : SetPieceBounds C e m)
    (coef : TensorMap (ChargedCoverReplay.Inputs W j) ChargedCoverReplay.Coefficients)
    (g : Region W FarField.PlaneTests) where
  seed : Parameter D → Tensor (Vec j)
  sample : Parameter D → Plane → PointCoef
  eval : ∀ (q : Parameter D) (p : Plane), p ∈ Z → ∀ ε > 0,
    coef.eval (query w (seed q) p ε) = coefficientArgs (sample q p)
  lower : ∀ (q : Parameter D) p, p ∈ Z → PointLE (sample q p) (pointCoefficients D q B p)
  admit : ∀ p ∈ Z, ∀ ε > 0, g.Mem w (FarField.planeTests ε p)

theorem pointCondition_of_passes (w : Tensor W) (D : CellLayerData k C e m) (s : Layout e m)
    (b : s.Bucket) (cls : s.Bucket → C) (A : PointEntry e m) (mc : ModeCharges) (Z : Set Plane)
    (links : LabelLinks D s cls) (pieces : LocalPieces w D s b Z A.pieces)
    (region_sub : Z ⊆ halfPlane) (measurable : MeasurableSet Z)
    (cover : A.charges.Covers mc (s.modes b) Z)
    (coef : TensorMap (ChargedCoverReplay.Inputs W j) ChargedCoverReplay.Coefficients)
    (charges : TensorMap [W,R0,R0] ChargedCoverReplay.Charges)
    (shift : TensorMap [W,R0,R0] [R0]) (g : Region W FarField.PlaneTests)
    (samples : LowerSamples w D Z (s.pieceBounds b (cls b) A.pieces) coef g)
    (charge_eval : ∀ p ∈ Z, charges.eval (FarField.planeInput w p) = chargeArgs A.charges p)
    (shift_eval : ∀ p ∈ Z, shift.eval (FarField.planeInput w p) = scalarArgs [A.shift p])
    (pass : ChargedCoverReplay.Passes
      (ChargedCoverReplay.pointCertificate (azimuthNat s b) g coef charges shift) w)
    (q : Parameter D) :
    IsOffModeCondition (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn mc D.azimuthOrder
      (A.decode s b cls Z) := by
  apply pointCondition_of_lower w D s b cls A mc Z links pieces region_sub measurable cover q
  intro p hp
  have h := ChargedCoverReplay.point_of_passes w (samples.seed q) p coef charges shift g (azimuthNat s b)
    (samples.sample q p) (pointCoefficients D q (s.pieceBounds b (cls b) A.pieces) p)
    A.charges (A.shift p) (samples.eval q p hp) (charge_eval p hp) (shift_eval p hp)
    (samples.admit p hp) (samples.lower q p hp) pass
  rwa [azimuthNat_eq] at h

theorem farCondition_of_passes (w : Tensor W) (D : CellLayerData k C e m) (s : Layout e m)
    (b : s.Bucket) (cls : s.Bucket → C) (A : FarEntry e m) (ec : EntryCharges)
    (links : LabelLinks D s cls) (pieces : LocalPieces w D s b (A.shape.region A.radius) A.pieces)
    (geometry : 0 < A.radius) (square_axial : A.shape = .square → s.isAxial b = true)
    (cover : ec.Covers (D.charges none) (s.modes b) (A.shape.region A.radius))
    (coef : TensorMap (ChargedCoverReplay.Inputs W j) ChargedCoverReplay.Coefficients)
    (charges : TensorMap [W,R0,R0] ChargedCoverReplay.Charges)
    (invSq : TensorMap [W] [R0]) (bounds : TensorMap [W] [R0,R0,R0])
    (g : Region W FarField.PlaneTests)
    (samples : LowerSamples w D (A.shape.region A.radius) (s.pieceBounds b (cls b) A.pieces) coef g)
    (charge_eval : ∀ p ∈ A.shape.region A.radius,
      charges.eval (FarField.planeInput w p) = chargeArgs ec p)
    (invSq_eval : invSq.eval (.cons w .nil) = scalarArgs [A.inverseSquare])
    (bounds_eval : bounds.eval (.cons w .nil) = scalarArgs [A.gradient,A.velocity,A.cross])
    (budgetPass : ChargedCoverReplay.Passes
      (ChargedCoverReplay.budgetCertificate A.shape (azimuthNat s b) invSq bounds) w)
    (rayPass : ChargedCoverReplay.Passes
      (ChargedCoverReplay.rayCertificate (azimuthNat s b) g coef charges bounds) w)
    (q : Parameter D) :
    IsExteriorCondition (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
      (D.charges none) D.azimuthOrder (A.decode s b cls ec) := by
  apply farCondition_of_lower w D s b cls A ec links pieces geometry square_axial cover
    (ChargedCoverReplay.budget_of_passes w s b A invSq bounds invSq_eval bounds_eval budgetPass) q
  intro p hp
  have h := ChargedCoverReplay.ray_of_passes w (samples.seed q) p coef charges bounds g (azimuthNat s b)
    (samples.sample q p) (pointCoefficients D q (s.pieceBounds b (cls b) A.pieces) p)
    ec A.gradient A.velocity A.cross (samples.eval q p hp) (charge_eval p hp) bounds_eval
    (samples.admit p hp) (samples.lower q p hp) rayPass
  rwa [azimuthNat_eq] at h

end
end AlpogeBuckmaster.Translation.ModeCover
