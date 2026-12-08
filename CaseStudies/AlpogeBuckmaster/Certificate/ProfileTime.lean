import Batteries.Tactic.OpenPrivate
import Certificate.ProfileField

namespace AlpogeBuckmaster.Translation.ProfileTime
open NumericalCertificates RealNode ProfileField
open private localValue FieldSpec.payload from Certificate.ProfileField

abbrev Query (c : Chart) (n : ℕ) := [Vec n,Vec c.parameters,R0,Vec 3]

def harmonic (r : Member) : ℤ := 2*r.label.2.1 - r.label.1

/-- A real time harmonic has derivative equal to its angular frequency
times the value at a quarter period ahead. A zero harmonic contributes zero. -/
def moveTime (c : Chart) (n : ℕ) (m : ℤ) : TensorMap (Query c n) (Query c n) :=
  tensorMap [w,q,σ,y] =>
    letTensor shifted : R0 := ∑ᵀ over [σ] => σ + 1/(4 * Expr.toReal (.integer m));
    yieldTensors [w,q,shifted,y]

def multiplyFrequency (m : ℤ) : TensorMap [Vec 3] [Vec 3] :=
  tensorMap [v] =>
    letTensor d : Vec 3 := ∑ᵀ (i) over [v[i] as a] => 2 * Expr.pi * Expr.toReal (.integer m) * a;
    yieldTensors [d]

def member (c : Chart) (r : Member) : TensorMap [r.localData c,Vec c.parameters,R0,Vec 3] [Vec 3] :=
  ((moveTime c (r.localSize c) (harmonic r)).pipeMaps (localValue c r)).pipeMaps
    (multiplyFrequency (harmonic r))

def memberAt (c : Chart) (n offset : ℕ) (r : Member) : TensorMap (Query c n) [Vec 3] :=
  let inputs : TensorMap (Query c n) [r.localData c,Vec c.parameters,R0,Vec 3] :=
    tensorMap [w,q,σ,y] =>
      letTensor block : r.localData c := gather c r offset w;
      yieldTensors [block,q,σ,y]
  inputs.pipeMaps (member c r)

private def addVectors : TensorMap [Vec 3,Vec 3] [Vec 3] :=
  tensorMap [l,r] =>
    letTensor s : Vec 3 := ∑ᵀ (i) over [l[i] as a,r[i] as b] => a+b;
    yieldTensors [s]

def sumTime (c : Chart) (n offset : ℕ) : List Member → TensorMap (Query c n) [Vec 3]
  | [] => tensorMap [_w,_q,_σ,_y] =>
    letTensor out : Vec 3 := ∑ᵀ (i) over [] => 0;
    yieldTensors [out]
  | r::rs => ((memberAt c n offset r).pairMaps (sumTime c n (offset+r.width) rs)).pipeMaps addVectors

/-- Time derivative of the ordinary packed field at fixed parameter and position. -/
def evaluate (c : Chart) (rs : List Member) :
    TensorMap [ProfileField.Data c rs,Vec c.parameters,R0,Vec 3] [Vec 3] :=
  sumTime c _ (common c) rs

def fieldAt (c : Chart) (f : FieldSpec) (n offset : ℕ) : TensorMap (Query c n) [Vec 3] :=
  let inputs : TensorMap (Query c n) [ProfileField.Data (f.chart c) f.members,Vec c.parameters,R0,Vec 3] :=
    tensorMap [w,q,σ,y] =>
      letTensor block : ProfileField.Data (f.chart c) f.members := extract c f offset w;
      yieldTensors [block,q,σ,y]
  inputs.pipeMaps (evaluate (f.chart c) f.members)

def tangents (c : Chart) (n start offset : ℕ) : List FieldSpec → TensorMap (Query c n) [Vec 3]
  | [] => tensorMap [_w,_q,_σ,_y] =>
    letTensor out : Vec 3 := ∑ᵀ (i) over [] => 0;
    yieldTensors [out]
  | f::fs =>
    let coord : TensorMap (Query c n) [R0] := tensorMap [_w,q,_σ,_y] =>
      letTensor qi : R0 := ∑ᵀ over [q[j] as z] => δ[j, .integer start] * z;
      yieldTensors [qi]
    ((coord.pairMaps (fieldAt c f n offset)).pairMaps
        (tangents c n (start+1) (offset+FieldSpec.payload f) fs)).pipeMaps
      (tensorMap [q,a,b] =>
        letTensor s : Vec 3 := ∑ᵀ (i) over [q,a[i] as u,b[i] as v] => q*u+v;
        yieldTensors [s])

/-- The affine profile's derivative uses the same parameter in the phase
and in the tangent weights. -/
def affine (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (_h : fs.length = c.parameters) :
    TensorMap [FamilyData c f fs,Vec c.parameters,R0,Vec 3] [Vec 3] :=
  ((fieldAt c f _ (header c)).pairMaps (tangents c _ 0 (header c+FieldSpec.payload f) fs)).pipeMaps addVectors

end AlpogeBuckmaster.Translation.ProfileTime
