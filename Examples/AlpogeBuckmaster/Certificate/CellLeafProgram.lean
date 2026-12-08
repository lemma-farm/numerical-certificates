import Certificate.CellLeafBounds
import Certificate.CellLeafData
import Certificate.CellLeafMatrix
import Certificate.CellLeafQuery
import Certificate.ModeCover

namespace AlpogeBuckmaster.Translation.CellLeafProgram
open NumericalCertificates RealNode ComplexNode

abbrev Tests (k : ℕ) := [Vec k,R0,R0,R0,CMat 3 3,CVec 3]
abbrev Args (P : TensorTy) (k : ℕ) := P :: Tests k
abbrev Sources (P : TensorTy) (k : ℕ) := [P,Vec k,R0,R0,R0,R0,CMat 3 3,CVec 3]
abbrev CoeffQuery (P : TensorTy) (k : ℕ) := [P,Vec k,R0,R0]
abbrev ChargeQuery (P : TensorTy) := [P,R0,R0]

/-- Retain the parameter and complex test pair, and replace the two real
coordinate seeds with the physical coordinates and radial factor. -/
def sources (walls : TensorMap [P] [Vec 4]) : TensorMap (Args P k) (Sources P k) :=
  let keep : TensorMap (Args P k) [P,Vec k] := tensorMap [w,q,_u,_v,_ε,_S,_V] => yieldTensors [w,q]
  let point : TensorMap (Args P k) [P,R0,R0] := tensorMap [w,_q,u,v,_ε,_S,_V] => yieldTensors [w,u,v]
  let tests : TensorMap (Args P k) [R0,CMat 3 3,CVec 3] := tensorMap [_w,_q,_u,_v,ε,S,V] => yieldTensors [ε,S,V]
  (keep.pairMaps (point.pipeMaps (CellLeafQuery.query walls))).pairMaps tests

def coeffArgs : TensorMap (Sources P k) (CoeffQuery P k) :=
  tensorMap [w,q,r,z,_rHat,_ε,_S,_V] => yieldTensors [w,q,r,z]

def chargeArgs : TensorMap (Sources P k) (ChargeQuery P) :=
  tensorMap [w,_q,r,z,_rHat,_ε,_S,_V] => yieldTensors [w,r,z]

def vectorArgs : TensorMap (Sources P k) [CMat 3 3,CVec 3,R0] :=
  tensorMap [_w,_q,_r,_z,_rHat,ε,S,V] => yieldTensors [S,V,ε]

def radialArgs : TensorMap (Sources P k) [R0] :=
  tensorMap [_w,_q,r,_z,_rHat,_ε,_S,_V] => yieldTensors [r]

def radialFactorArgs : TensorMap (Sources P k) [R0] :=
  tensorMap [_w,_q,_r,_z,rHat,_ε,_S,_V] => yieldTensors [rHat]

private def candidate : TensorMap (Sources P k) [P] := .ret (.cons .here .nil)

def evaluateMatrix (s : CellLeaf.Layout P n) (k : ℕ) (K : Fin n) (i : (s.mesh.cells K).resolved) :
    TensorMap (Sources P k) [CMat 12 12] :=
  let f := s.field K i
  let coords : TensorMap (Sources P k) [R0,R0] :=
    tensorMap [_w,_q,r,z,_rHat,_ε,_S,_V] => yieldTensors [r,z]
  ((candidate.pipeMaps f.coefficients).pairMaps coords).pipeMaps (CellLeaf.evaluate f.dr f.dz)

def tripleSlice (length offset : ℕ) : TensorMap [Vec length] [Vec 3] :=
  tensorMap [w] =>
    letTensor triple : Vec 3 := ShiftEnclosure.slice w offset;
    yieldTensors [triple]

def penaltyValues (s : CellLeaf.Layout P n) (k : ℕ) (K : Fin n) (i : (s.mesh.cells K).resolved) (offset : ℕ) :
    TensorMap (Sources P k) [Vec 3] :=
  (candidate.pipeMaps (s.field K i).penalties).pipeMaps (tripleSlice 6 offset)

def absorbValues (s : CellLeaf.Layout P n) (k : ℕ) (K : Fin n) (i : (s.mesh.cells K).resolved) :
    TensorMap (Sources P k) [Vec 3] :=
  let j := ⟨_, Finset.mem_image_of_mem WeightEnclosure.labelRepresentative i.property⟩
  (candidate.pipeMaps (s.floors K j)).pipeMaps (tripleSlice 5 2)

def matrixArgs (s : CellLeaf.Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (coeff : TensorMap (CoeffQuery P k) [Vec 3]) : TensorMap (Sources P k) CellLeafBounds.MatrixArgs :=
  (evaluateMatrix s k K i).pairMaps ((coeffArgs.pipeMaps coeff).pairMaps
    ((penaltyValues s k K i 0).pairMaps vectorArgs))

/-- The leading radius is retained solely for the pointwise domain mask. -/
def pointwiseArgs (k : ℕ) (s : CellLeaf.Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (charges : TensorMap (ChargeQuery P) [Vec 4]) : TensorMap (Sources P k) (R0 :: CellLeafBounds.PointwiseArgs) :=
  radialArgs.pairMaps ((evaluateMatrix s k K i).pairMaps ((penaltyValues s k K i 3).pairMaps
    ((absorbValues s k K i).pairMaps ((chargeArgs.pipeMaps charges).pairMaps
      (radialFactorArgs.pairMaps vectorArgs)))))

def maskedPointwise : TensorMap (R0 :: CellLeafBounds.PointwiseArgs) [R0] :=
  let raw : TensorMap (R0 :: CellLeafBounds.PointwiseArgs) CellLeafBounds.PointwiseArgs :=
    tensorMap [_r,A,box,absorb,ch,rHat,S,V,ε] => yieldTensors [A,box,absorb,ch,rHat,S,V,ε]
  let r : TensorMap (R0 :: CellLeafBounds.PointwiseArgs) [R0] := .ret (.cons .here .nil)
  let slack : TensorMap (R0 :: CellLeafBounds.PointwiseArgs) [R0] :=
    tensorMap [_r,_A,_box,_absorb,_ch,_rHat,_S,_V,ε] => yieldTensors [ε]
  ((r.pairMaps (raw.pipeMaps CellLeafBounds.pointwise)).pairMaps slack).pipeMaps CellLeafQuery.maskMargin

/-- Only common-parameter membership and positive slack are required. The
coordinate seeds and complex vector tests are unconstrained. -/
def premise (domain : Region P [Vec k]) : Region P (Tests k) :=
  let q : TensorMap (Args P k) [P,Vec k] := tensorMap [w,q,_u,_v,_ε,_S,_V] => yieldTensors [w,q]
  let slack : TensorMap (Args P k) [R0] := tensorMap [_w,_q,_u,_v,ε,_S,_V] => yieldTensors [ε]
  Region.inter ⟨domain.shapes, q.pipeMaps domain.residuals⟩ ⟨[[]],slack⟩

def matrixCertificate (s : CellLeaf.Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (walls : TensorMap [P] [Vec 4]) (domain : Region P [Vec k])
    (coeff : TensorMap (CoeffQuery P k) [Vec 3]) : Certificate P (Tests k) :=
  ModeCover.checked (shapes := [[]]) (premise domain) ((sources walls).pipeMaps (matrixArgs s K i coeff))
    CellLeafBounds.matrix

def pointwiseCertificate (s : CellLeaf.Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (walls : TensorMap [P] [Vec 4]) (domain : Region P [Vec k])
    (charges : TensorMap (ChargeQuery P) [Vec 4]) : Certificate P (Tests k) :=
  ModeCover.checked (shapes := [[]]) (premise domain) ((sources walls).pipeMaps (pointwiseArgs k s K i charges))
    maskedPointwise

end AlpogeBuckmaster.Translation.CellLeafProgram
