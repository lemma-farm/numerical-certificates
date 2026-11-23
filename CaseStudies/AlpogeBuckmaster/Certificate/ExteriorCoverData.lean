import Certificate.FarField
import Certificate.ModeCover

namespace AlpogeBuckmaster.Translation.ExteriorCoverData

open NumericalCertificates RealNode ComplexNode ModeCover
open FarField (PlaneTests)

structure ChargeLayout (width : ℕ) where
  cap : Fin width
  stretch : Fin width
  penalties : TensorMap [CVec width,R0,R0] [R0,R0,R0]

def readReal (slot : Fin width) : TensorMap [CVec width] [R0] :=
  tensorMap [w] =>
    letTensor value : R0 := CellRows.endpoint w slot.val;
    yieldTensors [value]

def modeValues (s : FarField.Layout width n c e m) : TensorMap [CVec width,R0,R0] [R0,R0,R0,R0] :=
  let L := s.weights.length
  (FarField.planeBound L s.strain).pairMaps ((FarField.planeBound L s.meanGrad).pairMaps
    ((FarField.planeBound L s.waveGrad).pairMaps (FarField.planeBound L s.length)))

abbrev EntryValues := [R0,R0,R0,R0,R0,R0,R0,R0]

/-- Every exterior point and ray use the same balancing length as the
far-field strain and vorticity envelopes. -/
def entryValues (s : FarField.Layout width n c e m) (a : ChargeLayout width) :
    TensorMap [CVec width,R0,R0] EntryValues :=
  let witness : TensorMap [CVec width,R0,R0] [CVec width] := .ret (.cons .here .nil)
  (witness.pipeMaps (readReal a.stretch)).pairMaps ((modeValues s).pairMaps a.penalties)

def slackRegion (P : TensorTy) : Region P [R0] :=
  ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩

private def planeSlack (P : TensorTy) : Region P PlaneTests :=
  ⟨[[]],tensorMap [_w,ε,_r,_z] => yieldTensors [ε]⟩

def exterior (s : FarField.Layout width n c e m) : Region (CVec width) PlaneTests :=
  let args : TensorMap (CVec width :: PlaneTests) (CellMesh.Data n :: PlaneTests) :=
    let witness : TensorMap (CVec width :: PlaneTests) [CVec width] := .ret (.cons .here .nil)
    (witness.pipeMaps s.walls).pairMaps (tensorMap [_w,ε,r,z] => yieldTensors [ε,r,z])
  ⟨(FarField.exteriorDomain n).shapes, args.pipeMaps (FarField.exteriorDomain n).residuals⟩

def stretchArgs (a : ChargeLayout width) : TensorMap [CVec width,R0] [R0,R0] :=
  let witness : TensorMap [CVec width,R0] [CVec width] := .ret (.cons .here .nil)
  (witness.pipeMaps (readReal a.stretch)).pairMaps (tensorMap [_w,ε] => yieldTensors [ε])

private def stretchKernel : TensorMap [R0,R0] [R0] :=
  tensorMap [x,ε] =>
    letTensor margin : R0 := ∑ᵀ over [x,ε] => ε + (x-Expr.sqrt (7/2));
    yieldTensors [margin]

/-- Weak comparison with the paper's exterior stretching cost. -/
def stretchCertificate (a : ChargeLayout width) : Certificate (CVec width) [R0] :=
  checked (shapes := [[]]) (slackRegion _) (stretchArgs a) stretchKernel

private def planeArgs (P : TensorTy) : TensorMap (P :: PlaneTests) [P,R0,R0] :=
  tensorMap [w,_ε,r,z] => yieldTensors [w,r,z]

private def planeWitness (P : TensorTy) : TensorMap (P :: PlaneTests) [P] :=
  .ret (.cons .here .nil)

private def keepSlack (P : TensorTy) : TensorMap (P :: PlaneTests) [R0] :=
  tensorMap [_w,ε,_r,_z] => yieldTensors [ε]

def penaltyArgs (a : ChargeLayout width) : TensorMap (CVec width :: PlaneTests) [R0,R0,R0,R0,R0,R0] :=
  ((planeWitness _).pipeMaps (readReal a.cap)).pairMaps
    (((planeArgs _).pipeMaps a.penalties).pairMaps
      (((planeWitness _).pipeMaps (readReal a.stretch)).pairMaps (keepSlack _)))

def penaltyCertificate (a : ChargeLayout width) : Certificate (CVec width) PlaneTests :=
  checked (shapes := [[],[],[],[],[],[],[]]) (planeSlack _) (penaltyArgs a) chargeSignsAndBounds

def modeBoundArgs (s : FarField.Layout width n c e m) (a : ChargeLayout width) :
    TensorMap (CVec width :: PlaneTests) [R0,R0,R0,R0,R0,R0] :=
  ((planeWitness _).pipeMaps (readReal a.cap)).pairMaps
    (((planeArgs _).pipeMaps (modeValues s)).pairMaps (keepSlack _))

/-- Bound both gradient products and each of the actual exterior mode charges
on the mesh complement, including its weak cell-wall convention. -/
def modeBoundCertificate (s : FarField.Layout width n c e m) (a : ChargeLayout width) :
    Certificate (CVec width) PlaneTests :=
  checked (shapes := [[],[],[],[],[]]) (exterior s) (modeBoundArgs s a) chargeBounds

def coverageArgs (s : FarField.Layout width n c e m) (a : ChargeLayout width) :
    TensorMap (CVec width :: PlaneTests) [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0] :=
  let source := ((planeWitness _).pipeMaps (readReal a.stretch)).pairMaps
    (((planeArgs _).pipeMaps (modeValues s)).pairMaps (keepSlack _))
  source.pipeMaps (tensorMap [stretch,strain,mean,wave,len,ε] =>
    yieldTensors [stretch,strain,mean,wave,len,strain,mean,wave,len,ε])

end AlpogeBuckmaster.Translation.ExteriorCoverData
