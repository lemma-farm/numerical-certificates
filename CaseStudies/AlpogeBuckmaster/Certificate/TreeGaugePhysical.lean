import Certificate.TreeGaugeMoments
import Certificate.TreeCandidatePack

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode

abbrev PressureArgs (rows terms : ℕ) := [Mat rows terms, Vec rows, Vec rows, Flags rows]

/-- Radial faces have one end. Horizontal faces retain their two weighted
primitive values separately. -/
def combineEnds (rows : ℕ) :
    TensorMap [Flags rows, Vec rows, Vec rows, Vec rows, Vec rows] [Vec rows,Vec rows] :=
  tensorMap [radial,hi1,lo1,hi2,lo2] =>
    letTensor top : Vec rows := ∑ᵀ (r) over [radial[r] as a,hi1[r] as b,lo1[r] as c,hi2[r] as d] =>
      δ[a]*d + (1-δ[a])*(b-c);
    letTensor bottom : Vec rows := ∑ᵀ (r) over [radial[r] as a,lo2[r] as b] => δ[a]*b;
    yieldTensors [top,bottom]

def endMoments (rows terms : ℕ) : TensorMap (PressureArgs rows terms) [Vec rows,Vec rows] :=
  let low : TensorMap (PressureArgs rows terms) [Mat rows terms, Vec rows] :=
    .ret (.cons .here (.cons (.next .here) .nil))
  let high : TensorMap (PressureArgs rows terms) [Mat rows terms, Vec rows] :=
    .ret (.cons .here (.cons (.next (.next .here)) .nil))
  let radial : TensorMap (PressureArgs rows terms) [Flags rows] :=
    .ret (.cons (.next (.next (.next .here))) .nil)
  (radial.pairMaps ((high.pipeMaps (TreeGauge.primitive rows terms 1)).pairMaps
    ((low.pipeMaps (TreeGauge.primitive rows terms 1)).pairMaps
      ((high.pipeMaps (TreeGauge.primitive rows terms 2)).pairMaps
        (low.pipeMaps (TreeGauge.primitive rows terms 2)))))).pipeMaps (combineEnds rows)

def unitMoment (rows : ℕ) : TensorMap [Vec rows,Vec rows] [Vec rows] :=
  tensorMap [hi,lo] =>
    letTensor value : Vec rows := ∑ᵀ (r) over [hi[r] as a,lo[r] as b] => a-b;
    yieldTensors [value]

/-- A selected endpoint belongs to at most one class. The two flag
matrices also encode the label and pressure-mode restrictions. -/
def directions (rows classes : ℕ) :
    TensorMap [Vec rows, Vec rows, ⟨.int,[rows,classes]⟩, ⟨.int,[rows,classes]⟩] [Mat rows classes] :=
  tensorMap [top,bottom,highOwner,lowOwner] =>
    letTensor value : Mat rows classes :=
      ∑ᵀ (r,c) over [top[r] as a,bottom[r] as b,highOwner[r,c] as h,lowOwner[r,c] as l] =>
        Expr.toReal h * a - Expr.toReal l * b;
    yieldTensors [value]

end AlpogeBuckmaster.Translation.TreeGaugePhysical
