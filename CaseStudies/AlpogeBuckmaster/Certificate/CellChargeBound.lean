import Certificate.CellLeafQuery
import Certificate.FarField
import Certificate.CellMesh
import Certificate.CellBoxReplay

namespace AlpogeBuckmaster.Translation.CellChargeBound

open NumericalCertificates RealNode ComplexNode

/-- All rows use the same reference and Hessian. Plane data is selected by the
resolved label, and every program receives the same closed-rectangle point. -/
structure Layout (P : TensorTy) (n : ℕ) where
  mesh : CellMesh.Layout n
  walls : Fin n → TensorMap [P] [Vec 4]
  charges : (K : Fin n) → {i // i ∈ (mesh.cells K).resolved} → TensorMap [P,R0,R0] [Vec 4]
  shift : ShiftEnclosure.Layout
  reference : TensorMap [P] [ShiftEnclosure.Data shift]
  hessian : TensorMap [P,R0,Vec 3] [DefectFields.H3]
  meanCoefficient : TensorMap [P,R0,R0] [CMat 3 3]

abbrev Tests := [R0,R0,R0,R0,R0,Vec 3,CVec 3,Vec 3]
abbrev Args (P : TensorTy) := P :: Tests

def installPoint (P : TensorTy) : TensorMap [P,R0,R0,R0,Vec 3,CVec 3,Vec 3,R0,R0,R0] (Args P) :=
  tensorMap [w,ε,σ,θ,seed,v,u,r,z,_rHat] => yieldTensors [w,ε,r,z,σ,θ,seed,v,u]

def query (walls : TensorMap [P] [Vec 4]) : TensorMap (Args P) (Args P) :=
  let plane : TensorMap (Args P) [P,R0,R0] := tensorMap [w,_ε,x,z,_σ,_θ,_seed,_v,_u] => yieldTensors [w,x,z]
  let retain : TensorMap (Args P) [P,R0,R0,R0,Vec 3,CVec 3,Vec 3] :=
    tensorMap [w,ε,_x,_z,σ,θ,seed,v,u] => yieldTensors [w,ε,σ,θ,seed,v,u]
  (retain.pairMaps (plane.pipeMaps (CellLeafQuery.query walls))).pipeMaps (installPoint P)

def plane (P : TensorTy) : TensorMap (Args P) [P,R0,R0] :=
  tensorMap [w,_ε,r,z,_σ,_θ,_seed,_v,_u] => yieldTensors [w,r,z]

def rotatedPoint (P : TensorTy) : TensorMap (Args P) [Vec 3] :=
  let args : TensorMap (Args P) [R0,R0,R0] :=
    tensorMap [_w,_ε,r,z,_σ,θ,_seed,_v,_u] => yieldTensors [r,z,θ]
  args.pipeMaps FarField.cylindricalPoint

def readCharge (charge : TensorMap [P,R0,R0] [Vec 4]) (slot : Nat) : TensorMap (Args P) [R0] :=
  ((plane P).pipeMaps charge).pipeMaps (tensorMap [w] =>
    letTensor a : R0 := ShiftEnclosure.readAt w slot;
    yieldTensors [a])

def referenceArgs (s : Layout P n) (c : TensorMap [P,R0,R0] [Vec 4]) :
    TensorMap (Args P) (FarFieldStrain.ReferenceInputs s.shift) :=
  let retain : TensorMap (Args P) [R0,R0] :=
    tensorMap [_w,ε,_r,_z,σ,_θ,_seed,_v,_u] => yieldTensors [ε,σ]
  let seed : TensorMap (Args P) [Vec 3] :=
    tensorMap [_w,_ε,_r,_z,_σ,_θ,seed,_v,_u] => yieldTensors [seed]
  let w : TensorMap (Args P) [P] := .ret (.cons .here .nil)
  (w.pipeMaps s.reference).pairMaps
    ((readCharge c 0).pairMaps (retain.pairMaps ((rotatedPoint P).pairMaps seed)))

def meanArgs (s : Layout P n) (c : TensorMap [P,R0,R0] [Vec 4]) :
    TensorMap (Args P) [CMat 3 3,CVec 3,R0,R0] :=
  let dir : TensorMap (Args P) [CVec 3] :=
    tensorMap [_w,_ε,_r,_z,_σ,_θ,_seed,v,_u] => yieldTensors [v]
  let slack : TensorMap (Args P) [R0] := .ret (.cons (.next .here) .nil)
  ((plane P).pipeMaps s.meanCoefficient).pairMaps (dir.pairMaps ((readCharge c 1).pairMaps slack))

def hessianArgs (P : TensorTy) : TensorMap (Args P) [P,R0,Vec 3] :=
  let head : TensorMap (Args P) [P,R0] :=
    tensorMap [w,_ε,_r,_z,σ,_θ,_seed,_v,_u] => yieldTensors [w,σ]
  head.pairMaps (rotatedPoint P)

def waveArgs (s : Layout P n) (c : TensorMap [P,R0,R0] [Vec 4]) :
    TensorMap (Args P) [DefectFields.H3, CMat 3 3,R0,Vec 3,R0,R0] :=
  let dir : TensorMap (Args P) [R0,Vec 3] :=
    tensorMap [_w,_ε,_r,_z,_σ,θ,_seed,_v,u] => yieldTensors [θ,u]
  let slack : TensorMap (Args P) [R0] := .ret (.cons (.next .here) .nil)
  ((hessianArgs P).pipeMaps s.hessian).pairMaps
    (((plane P).pipeMaps s.meanCoefficient).pairMaps
      (dir.pairMaps ((readCharge c 2).pairMaps slack)))

def stepArg (s : Layout P n) : TensorMap (Args P) [R0] :=
  let w : TensorMap (Args P) [P] := .ret (.cons .here .nil)
  (w.pipeMaps s.reference).pipeMaps (FarField.readStep s.shift)

def curlSign : TensorMap [R0,R0] [R0] :=
  tensorMap [a,ε] =>
    letTensor margin : R0 := ∑ᵀ over [a,ε] => a+ε;
    yieldTensors [margin]

/-- The same displacement step and directional bounds are tested on the
closed cell. Mean and wave residuals share the zero Fourier coefficient. -/
def rowAtCharge (s : Layout P n) (K : Fin n) (c : TensorMap [P,R0,R0] [Vec 4]) : Region P Tests :=
  let q := query (s.walls K)
  let slack : TensorMap (Args P) [R0] := .ret (.cons (.next .here) .nil)
  let strainSign := ((readCharge c 0).pairMaps slack).pipeMaps curlSign
  (⟨[[]], stepArg s⟩ : Region P Tests).inter <|
    (⟨[[]], q.pipeMaps strainSign⟩ : Region P Tests).inter <|
    (⟨[[]], q.pipeMaps ((referenceArgs s c).pipeMaps (FarFieldStrain.referenceSecants s.shift))⟩ : Region P Tests).inter <|
    (⟨[[]], q.pipeMaps ((meanArgs s c).pipeMaps FarFieldVort.mean)⟩ : Region P Tests).inter
    ⟨[[]], q.pipeMaps ((waveArgs s c).pipeMaps FarFieldVort.wave)⟩

def rowAt (s : Layout P n) (K : Fin n) (i : {i // i ∈ (s.mesh.cells K).resolved}) : Region P Tests :=
  rowAtCharge s K (s.charges K i)

def rows (s : Layout P n) : List (Region P Tests) :=
  (List.finRange n).flatMap fun K => (CellBoxReplay.labelList (s.mesh.cells K).resolved).map (rowAt s K)

def premise : Region P Tests := ⟨[[]], .ret (.cons (.next .here) .nil)⟩

def certificate (s : Layout P n) : Certificate P Tests where
  premise := premise
  conclusion := (rows s).foldr Region.inter ⟨[], .ret .nil⟩

end AlpogeBuckmaster.Translation.CellChargeBound
