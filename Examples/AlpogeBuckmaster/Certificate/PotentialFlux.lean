import Certificate.PotentialScalarEval
import Certificate.PinCartesian

namespace AlpogeBuckmaster.Translation.PotentialEvaluation
open NumericalCertificates RealNode
noncomputable section

abbrev FluxPrepared (P : TensorTy) := [P,R0,R0,C0,R0,R0,Vec 3,R0]

def prepareFlux (c : PotentialEntry.ChartLayout P) : TensorMap (Query P) (FluxPrepared P) :=
  let geometry : TensorMap (Query P) [Vec 3,R0] := tensorMap [_w,_σ,y] =>
    letTensor sq : R0 := ShiftEnclosure.normSq y;
    letTensor r : R0 := ∑ᵀ over [sq] => Expr.sqrt sq;
    yieldTensors [y,r]
  (radialPrepared c).pairMaps geometry

def fluxDirections (P : TensorTy) (i : Fin 3) : TensorMap (FluxPrepared P) [R0,R0] :=
  tensorMap [_w,_t,x,_u,_σ,_phase,y,r] =>
    letTensor radial : R0 := ∑ᵀ over [y[j] as y,r] => δ[j,.integer i.val]*y/r;
    letTensor polar : R0 := ∑ᵀ over [radial,x] =>
      let axial : Expr _ .real := δ[.integer i.val,2]
      axial * (-(1-x^2)) + (1-axial)*x*radial;
    yieldTensors [radial,polar]

def mixFlux : TensorMap [C0,C0,R0,R0] [C0] :=
  tensorMap [a,b,r,p] =>
    letTensor out : C0 := ∑ᵀ over [a,b,r,p] => a*Expr.toComplex r + b*Expr.toComplex p;
    yieldTensors [out]

def fluxComponent (s : PotentialSeries.KeyLayout P) (q : PotentialSeries.Key) (i : Fin 3)
    (b : PotentialSeries.Component) : TensorMap (FluxPrepared P) [C0] :=
  let radialInputs : TensorMap (FluxPrepared P) (RadialPrepared P) :=
    tensorMap [w,t,x,u,σ,φ,_y,_r] => yieldTensors [w,t,x,u,σ,φ]
  let (shift,sine) : ℤ × Bool := match b with
    | .plus => (1,true)
    | .minus => (-1,true)
    | .axial => (0,false)
  let t := 2*q.1.2-q.1.1
  let m := q.1.1*ProfileKey.azimuthOrder+shift
  (((radialInputs.pipeMaps (scalarPotential (s.radialFlux b) t m q.2 sine)).pairMaps
      (radialInputs.pipeMaps (scalarPotential (s.polarFlux b) t m q.2 sine))).pairMaps
      (fluxDirections P i)).pipeMaps mixFlux

def fluxColumnTerm (s : PotentialSeries.KeyLayout P) (q : PotentialSeries.Key) (i : Fin 3) :
    TensorMap (FluxPrepared P) [Vec 3] :=
  (((fluxComponent s q i .plus).pairMaps (fluxComponent s q i .minus)).pairMaps
    (fluxComponent s q i .axial)).pipeMaps realComponents

def placeColumn (i : Fin 3) : TensorMap [Vec 3] [Mat 3 3] :=
  tensorMap [v] =>
    letTensor mat : Mat 3 3 := ∑ᵀ (a,b) over [v[a] as x] => δ[b,.integer i.val]*x;
    yieldTensors [mat]

/-- All the Cartesian columns of the potential flux, including both
radial and polar factors and all retained plus, minus and axial modes. -/
def fluxField (c : PotentialEntry.ChartLayout P) (s : PotentialSeries.Layout P) :
    TensorMap (Query P) [Mat 3 3] :=
  (prepareFlux c).pipeMaps (PinCartesian.sumMatrices (fun i =>
    (sumVectors (fun q => fluxColumnTerm (s.data q) q i) s.keys.toFinset.toList).pipeMaps (placeColumn i))
    (List.finRange 3))

end
end AlpogeBuckmaster.Translation.PotentialEvaluation
