import Certificate.PotentialCyl
import Certificate.PotentialCoordinates
import Certificate.JetSelected

namespace AlpogeBuckmaster.Translation.PotentialEvaluation
open NumericalCertificates RealNode
noncomputable section

abbrev Query (P : TensorTy) := [P,R0,Vec 3]
abbrev Prepared (P : TensorTy) := [P,R0,R0,C0,R0]

def prepare (P : TensorTy) : TensorMap (Query P) (Prepared P) :=
  let data : TensorMap (Query P) [P] := tensorMap [w,_σ,_y] => yieldTensors [w]
  let point : TensorMap (Query P) [Vec 3] := tensorMap [_w,_σ,y] => yieldTensors [y]
  let time : TensorMap (Query P) [R0] := tensorMap [_w,σ,_y] => yieldTensors [σ]
  (data.pairMaps (point.pipeMaps cylindricalCoords)).pairMaps time

def splineSample (s : PotentialCyl.SplineLayout P) (dr dz : Nat) : TensorMap (Prepared P) [C0] :=
  let data : TensorMap (Prepared P) [P] := tensorMap [w,_r,_z,_u,_σ] => yieldTensors [w]
  let q : TensorMap (Prepared P) [R0,R0] := tensorMap [_w,r,z,_u,_σ] => yieldTensors [r,z]
  ((data.pipeMaps s.data).pairMaps q).pipeMaps (JetSpline.selectedDerivative s.t s.x dr dz)

def labelSample (m : ℕ) (l : ℤ × ℤ) (P : TensorTy) : TensorMap (Prepared P) [C0] :=
  let q : TensorMap (Prepared P) [C0,R0] := tensorMap [_w,_r,_z,u,σ] => yieldTensors [u,σ]
  q.pipeMaps (character (2*l.2-l.1) (l.1*m))

def frameSample (a : Fin 3) (P : TensorTy) : TensorMap (Prepared P) [Vec 3] :=
  let q : TensorMap (Prepared P) [C0] := tensorMap [_w,_r,_z,u,_σ] => yieldTensors [u]
  q.pipeMaps (frame a)

def scaleMode : TensorMap [C0,C0,R0,Vec 3] [Vec 3] :=
  tensorMap [phase,amp,r,v] =>
    letTensor coef : R0 := ∑ᵀ over [phase,amp,r] => (phase*Expr.toComplex r*amp).re;
    letTensor out : Vec 3 := ∑ᵀ (i) over [coef,v[i] as x] => coef*x;
    yieldTensors [out]

def cylindricalTerm (s : PotentialCyl.Layout P) (m : ℕ) (l : ℤ × ℤ) (a : Fin 3) :
    TensorMap (Prepared P) [Vec 3] :=
  let rad : TensorMap (Prepared P) [R0] := tensorMap [_w,r,_z,_u,_σ] => yieldTensors [r]
  (((labelSample m l P).pairMaps (splineSample (s.amp l a) 0 0)).pairMaps
    (rad.pairMaps (frameSample a P))).pipeMaps scaleMode

private def addVectors : TensorMap [Vec 3,Vec 3] [Vec 3] :=
  tensorMap [a,b] =>
    letTensor v : Vec 3 := ∑ᵀ (i) over [a[i] as x,b[i] as y] => x+y;
    yieldTensors [v]

def sumVectors (f : α → TensorMap Γ [Vec 3]) : List α → TensorMap Γ [Vec 3]
  | [] => .bind (t := Vec 3) (∑ᵀ (i) over [] => 0) (.ret (.cons .here .nil))
  | a::rest => ((f a).pairMaps (sumVectors f rest)).pipeMaps addVectors

/-- The finite sum uses the paper's deduplicated label set and all three
cylindrical frame directions. -/
def cylindricalField (s : PotentialCyl.Layout P) (m : ℕ) : TensorMap (Query P) [Vec 3] :=
  (prepare P).pipeMaps (sumVectors (fun (la : (ℤ × ℤ) × Fin 3) => cylindricalTerm s m la.1 la.2)
    (s.labels.toFinset.toList.flatMap fun l => (List.finRange 3).map fun a => (l,a)))

end
end AlpogeBuckmaster.Translation.PotentialEvaluation
