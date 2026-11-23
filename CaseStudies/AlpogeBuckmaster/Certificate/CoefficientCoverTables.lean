import Certificate.ExteriorCoverData
import Certificate.ModeCoverLabels
import Certificate.ModeCoverGeometry

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure

open NumericalCertificates RealNode ComplexNode
open WeightEnclosure (ChartBoundLayout)
open Breakdown.CertCell (labelHarmonic)

abbrev CoverPoint (width : ℕ) := [CVec width,R0,R0]
abbrev CoverCoefficients := [R0,R0,R0,R0,R0]

/-- Each setwise interaction bound is evaluated on the same physical chart as the weights. -/
structure PieceLayout (width e m : ℕ) where
  epsFreq : Fin e → Fin width
  muFreq : Fin m → Fin width
  epsInward : Fin e → Fin 4 → ChartBoundLayout width
  epsOutward : Fin e → Fin 4 → ChartBoundLayout width
  muInward : Fin m → Fin 4 → ChartBoundLayout width
  muOutward : Fin m → Fin 4 → ChartBoundLayout width

private def packed (width : ℕ) : TensorMap (CoverPoint width) [CVec width] :=
  .ret (.cons .here .nil)

def coverColumn (slot : Fin width) : TensorMap (CoverPoint width) [R0] :=
  (packed width).pipeMaps (ExteriorCoverData.readReal slot)

def PieceLayout.epsFrequencyMap (a : PieceLayout width e m) (i : Fin e) :
    TensorMap (CoverPoint width) [R0] :=
  coverColumn (a.epsFreq i)

def PieceLayout.muFrequencyMap (a : PieceLayout width e m) (i : Fin m) :
    TensorMap (CoverPoint width) [R0] :=
  coverColumn (a.muFreq i)

abbrev PieceLayout.epsInwardMap (length : Fin width) (a : PieceLayout width e m)
    (i : Fin e) (j : Fin 4) := FarField.planeBound length (a.epsInward i j)

abbrev PieceLayout.epsOutwardMap (length : Fin width) (a : PieceLayout width e m)
    (i : Fin e) (j : Fin 4) := FarField.planeBound length (a.epsOutward i j)

abbrev PieceLayout.muInwardMap (length : Fin width) (a : PieceLayout width e m)
    (i : Fin m) (j : Fin 4) := FarField.planeBound length (a.muInward i j)

abbrev PieceLayout.muOutwardMap (length : Fin width) (a : PieceLayout width e m)
    (i : Fin m) (j : Fin 4) := FarField.planeBound length (a.muOutward i j)

private def fourBounds (length : Fin width) (b : Fin 4 → ChartBoundLayout width) :
    TensorMap (CoverPoint width) [R0,R0,R0,R0] :=
  (FarField.planeBound length (b 0)).pairMaps
    ((FarField.planeBound length (b 1)).pairMaps
      ((FarField.planeBound length (b 2)).pairMaps (FarField.planeBound length (b 3))))

/-- Frequency, four inward bounds, and four outward bounds of an epsilon piece. -/
def PieceLayout.epsMap (length : Fin width) (a : PieceLayout width e m) (i : Fin e) :
    TensorMap (CoverPoint width) [R0,R0,R0,R0,R0,R0,R0,R0,R0] :=
  (a.epsFrequencyMap i).pairMaps
    ((fourBounds length (a.epsInward i)).pairMaps (fourBounds length (a.epsOutward i)))

/-- Frequency, inward velocity, outward velocity, and outward velocity gradient of a mu piece. -/
def PieceLayout.muMap (length : Fin width) (a : PieceLayout width e m) (i : Fin m) :
    TensorMap (CoverPoint width) [R0,R0,R0,R0] :=
  (a.muFrequencyMap i).pairMaps
    ((FarField.planeBound length (a.muInward i 0)).pairMaps
      ((FarField.planeBound length (a.muOutward i 0)).pairMaps
        (FarField.planeBound length (a.muOutward i 1))))

private def coverBit (width : ℕ) (member : Bool) : TensorMap (CoverPoint width) [R0] :=
  tensorMap [_w,_r,_z] =>
    letTensor flag : R0 := ∑ᵀ over [] => if member then 1 else 0;
    yieldTensors [flag]

/-- Tail buckets have zero membership, frequency and harmonic bounds. -/
def PieceLayout.epsSetMap (length : Fin width) (a : PieceLayout width e m)
    (s : ModeCoverLabels.Layout e m) (b : s.Bucket) (i : Fin e) :
    TensorMap (CoverPoint width) [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0] :=
  match b with
  | .inl ι =>
    (coverBit width (ModeCoverLabels.signedMember (s.eps i) (labelHarmonic s.azimuth ι.val))).pairMaps
      (a.epsMap length i)
  | .inr _ => tensorMap [_w,_r,_z] =>
    letTensor zero : R0 := ∑ᵀ over [] => 0;
    yieldTensors [zero,zero,zero,zero,zero,zero,zero,zero,zero,zero]

def PieceLayout.muSetMap (length : Fin width) (a : PieceLayout width e m)
    (s : ModeCoverLabels.Layout e m) (b : s.Bucket) (i : Fin m) :
    TensorMap (CoverPoint width) [R0,R0,R0,R0,R0,R0] :=
  match b with
  | .inl ι =>
    let insert : TensorMap [R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0,R0] :=
      tensorMap [member,freq,iw,ow,og] =>
        letTensor zero : R0 := ∑ᵀ over [] => 0;
        yieldTensors [member,freq,iw,zero,ow,og]
    ((coverBit width (ModeCoverLabels.signedMember (s.mu i) (labelHarmonic s.azimuth ι.val)))
      |>.pairMaps (a.muMap length i)).pipeMaps insert
  | .inr _ => tensorMap [_w,_r,_z] =>
    letTensor zero : R0 := ∑ᵀ over [] => 0;
    yieldTensors [zero,zero,zero,zero,zero,zero]

structure FarLayout (width e m : ℕ) where
  shape : ModeCover.Shape
  radius : Fin width
  pieces : PieceLayout width e m
  inverseSquare : Fin width
  gradient : Fin width
  velocity : Fin width
  cross : Fin width

structure CompactLayout (width e m : ℕ) where
  pieces : PieceLayout width e m
  shift : ChartBoundLayout width

abbrev CompactLayout.shiftMap (length : Fin width) (a : CompactLayout width e m) :=
  FarField.planeBound length a.shift

structure ResolvedColumns (width : ℕ) where
  hess : Fin width
  curlHess : Fin width
  curl : Fin width
  strain : Fin width
  velocity : Fin width

def ResolvedColumns.read (a : ResolvedColumns width) : TensorMap [CVec width] CoverCoefficients :=
  let entry := ExteriorCoverData.readReal
  (entry a.hess).pairMaps ((entry a.curlHess).pairMaps ((entry a.curl).pairMaps
    ((entry a.strain).pairMaps (entry a.velocity))))

/-- The static layout locates the cover tables on the original parent tensor. -/
structure CoverTableLayout (width n : ℕ) {e m : ℕ} (s : ModeCoverLabels.Layout e m) where
  length : Fin width
  cell : Fin n → s.Bucket → PieceLayout width e m
  far : s.Bucket → FarLayout width e m
  compact : s.Bucket → CompactLayout width e m
  floor : Fin width
  resolvedFloor : Fin width
  resolved : Fin n → List (ModeCoverLabels.Label × ResolvedColumns width)

def CoverTableLayout.floorMap (a : CoverTableLayout width n s) : TensorMap [CVec width] [R0] :=
  ExteriorCoverData.readReal a.floor

def CoverTableLayout.resolvedFloorMap (a : CoverTableLayout width n s) :
    TensorMap [CVec width] [R0] :=
  ExteriorCoverData.readReal a.resolvedFloor

/-- A static mode query can be resolved by the finite layout before evaluating the program. -/
def CoverTableLayout.resolvedMap (a : CoverTableLayout width n s)
    (K : Fin n) (ι : ModeCoverLabels.Label) : TensorMap [CVec width] CoverCoefficients :=
  match (a.resolved K).find? (fun row => row.1 == ι) with
  | some row => row.2.read
  | none => tensorMap [_w] =>
    letTensor zero : R0 := ∑ᵀ over [] => 0;
    yieldTensors [zero,zero,zero,zero,zero]

end AlpogeBuckmaster.Translation.CoefficientEnclosure
