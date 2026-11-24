import Certificate.ModeCoverData
import Certificate.ModeCoverLabels
import Certificate.ModeCover
import Certificate.ExteriorCoverData

namespace AlpogeBuckmaster.Translation.ChargedCoverReplay

open NumericalCertificates RealNode ModeCover
open FarField (PlaneTests)

abbrev Inputs (P : TensorTy) (k : ℕ) := P :: Vec k :: PlaneTests
abbrev Coefficients := [R0,R0,R0,R0,R0,R0]
abbrev Charges := ExteriorCoverData.EntryValues

def azimuthNat (s : ModeCoverLabels.Layout nE nM) : s.Bucket → ℕ
  | .inl ι => (Breakdown.CertCell.labelAzimuth s.azimuth ι).natAbs
  | .inr true => 0
  | .inr false => s.azimuth

private def plane (P : TensorTy) (k : ℕ) : TensorMap (Inputs P k) [P,R0,R0] :=
  tensorMap [w,_seed,_ε,r,z] => yieldTensors [w,r,z]

private def scalarLiteral (T : List TensorTy) (n : ℕ) : TensorMap T [R0] :=
  .bind (t := R0) (∑ᵀ over [] => Expr.toReal (.integer (n : ℤ))) (.ret (.cons .here .nil))

/-- Charge the lower point coefficients at the very point passed to the
coefficient and shift maps. -/
def pointArgsMap (azimuth : ℕ) (coef : TensorMap (Inputs P k) Coefficients)
    (charges : TensorMap [P,R0,R0] Charges) (shift : TensorMap [P,R0,R0] [R0]) :
    TensorMap (Inputs P k) (StretchArgs ++ [R0,R0,R0,R0]) :=
  let r : TensorMap (Inputs P k) [R0] := tensorMap [_w,_seed,_ε,r,_z] => yieldTensors [r]
  let slack : TensorMap (Inputs P k) [R0] := tensorMap [_w,_seed,ε,_r,_z] => yieldTensors [ε]
  (coef.pairMaps ((plane P k).pipeMaps charges)).pairMaps
    ((scalarLiteral _ azimuth).pairMaps (r.pairMaps (((plane P k).pipeMaps shift).pairMaps slack)))

def pointCertificate (azimuth : ℕ) (g : Region P PlaneTests)
    (coef : TensorMap (Inputs P k) Coefficients) (charges : TensorMap [P,R0,R0] Charges)
    (shift : TensorMap [P,R0,R0] [R0]) : Certificate P (Vec k :: PlaneTests) :=
  checked (shapes := [[],[],[],[],[]]) (ModeCoverData.withSeed k g)
    (pointArgsMap azimuth coef charges shift) chargedPointTest

/-- The ray samples the same charged coefficients as the compact part.
Its last three scalar inputs are the decoded ray bounds. -/
def rayArgsMap (azimuth : ℕ) (coef : TensorMap (Inputs P k) Coefficients)
    (charges : TensorMap [P,R0,R0] Charges) (bounds : TensorMap [P] [R0,R0,R0]) :
    TensorMap (Inputs P k) (StretchArgs ++ [R0,R0,R0,R0,R0,R0,R0]) :=
  let w : TensorMap (Inputs P k) [P] := .ret (.cons .here .nil)
  let rz : TensorMap (Inputs P k) [R0,R0] := tensorMap [_w,_seed,_ε,r,z] => yieldTensors [r,z]
  let slack : TensorMap (Inputs P k) [R0] := tensorMap [_w,_seed,ε,_r,_z] => yieldTensors [ε]
  (coef.pairMaps ((plane P k).pipeMaps charges)).pairMaps
    ((scalarLiteral _ azimuth).pairMaps (rz.pairMaps ((w.pipeMaps bounds).pairMaps slack)))

def rayCertificate (azimuth : ℕ) (g : Region P PlaneTests)
    (coef : TensorMap (Inputs P k) Coefficients) (charges : TensorMap [P,R0,R0] Charges)
    (bounds : TensorMap [P] [R0,R0,R0]) : Certificate P (Vec k :: PlaneTests) :=
  checked (shapes := [[],[],[],[]]) (ModeCoverData.withSeed k g)
    (rayArgsMap azimuth coef charges bounds) chargedExteriorPoint

private def budgetUpper (shape : ModeCover.Shape) (azimuth : ℕ) : TensorMap T [R0] :=
  match shape with
  | .ray => .bind (t := R0) (∑ᵀ over [] => (1/4) + Expr.toReal (.integer (Int.ofNat (azimuth-1))) ^ 2)
      (.ret (.cons .here .nil))
  | .square => scalarLiteral T 2

def budgetArgsMap (shape : ModeCover.Shape) (azimuth : ℕ)
    (invSq : TensorMap [P] [R0]) (bounds : TensorMap [P] [R0,R0,R0]) :
    TensorMap [P,R0] [R0,R0,R0,R0,R0,R0] :=
  let head : TensorMap [P,R0] [P] := .ret (.cons .here .nil)
  let fields := head.pipeMaps bounds
  let finish : TensorMap [R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0,R0] :=
    tensorMap [a,g,v,c,u,ε] => yieldTensors [a,g,v,u,c,ε]
  ((head.pipeMaps invSq).pairMaps (fields.pairMaps ((budgetUpper shape azimuth).pairMaps
    (tensorMap [_w,ε] => yieldTensors [ε])))).pipeMaps finish

def budgetCertificate (shape : ModeCover.Shape) (azimuth : ℕ)
    (invSq : TensorMap [P] [R0]) (bounds : TensorMap [P] [R0,R0,R0]) : Certificate P [R0] :=
  checked (shapes := [[],[],[],[],[]]) (ExteriorCoverData.slackRegion P)
    (budgetArgsMap shape azimuth invSq bounds) exteriorBudget

end AlpogeBuckmaster.Translation.ChargedCoverReplay
