import Certificate.PotentialCylEval
import Certificate.PotentialEntries

namespace AlpogeBuckmaster.Translation.PotentialEvaluation
open NumericalCertificates RealNode
noncomputable section

abbrev RadialPrepared (P : TensorTy) := [P,R0,R0,C0,R0,R0]

def chartColumns (c : PotentialEntry.ChartLayout P) : TensorMap [P] [R0,R0,R0] :=
  let p := (StepPhase.Data c.chart.stepCells c.chart.stepDegree).shape.head!
  c.data.pipeMaps (tensorMap [w] =>
    letTensor L : R0 := ShiftEnclosure.readAt w 0;
    letTensor A : R0 := ShiftEnclosure.readAt w p;
    letTensor B : R0 := ShiftEnclosure.readAt w (p+1);
    yieldTensors [L,A,B])

def radialGeometry (P : TensorTy) :
    TensorMap (Prepared P ++ [R0,R0,R0,R0]) (RadialPrepared P) :=
  tensorMap [w,_r,z,u,σ,sq,L,A,B] =>
    letTensor radius : R0 := ∑ᵀ over [sq] => Expr.sqrt sq;
    letTensor t : R0 := ∑ᵀ over [radius,L] => radius/(radius+L);
    letTensor x : R0 := ∑ᵀ over [radius,z] => z/radius;
    letTensor phase : R0 := ∑ᵀ over [A,B,sq] => A*Expr.log (1+sq/B);
    yieldTensors [w,t,x,u,σ,phase]

def radialPrepared (c : PotentialEntry.ChartLayout P) : TensorMap (Query P) (RadialPrepared P) :=
  let field : TensorMap (Query P) [P] := tensorMap [w,_σ,_y] => yieldTensors [w]
  let sq : TensorMap (Query P) [R0] := tensorMap [_w,_σ,y] =>
    letTensor out : R0 := ShiftEnclosure.normSq y;
    yieldTensors [out]
  ((prepare P).pairMaps (sq.pairMaps (field.pipeMaps (chartColumns c)))).pipeMaps (radialGeometry P)

def radialSpline (s : PotentialSeries.ScalarLayout P) (dt dx : ℕ) :
    TensorMap (RadialPrepared P) [C0] :=
  let data : TensorMap (RadialPrepared P) [P] := tensorMap [w,_t,_x,_u,_σ,_phase] => yieldTensors [w]
  let q : TensorMap (RadialPrepared P) [R0,R0] := tensorMap [_w,t,x,_u,_σ,_phase] => yieldTensors [t,x]
  ((data.pipeMaps s.jet).pairMaps q).pipeMaps (JetSpline.selectedDerivative s.t s.x dt dx)

def scalePotential (lo hi axis : ℕ) (sine : Bool) (κ : ℤ) :
    TensorMap [C0,C0,R0,R0,R0] [C0] :=
  tensorMap [amp,χ,t,x,phase] =>
    letTensor out : C0 := ∑ᵀ over [amp,χ,t,x,phase] =>
      let θ := Expr.toReal (.integer κ)*phase
      let polar := 1-x^2
      let char := χ * Expr.pair (Expr.cos θ) (Expr.sin θ)
      char * Expr.toComplex (t^lo*(1-t)^hi) *
        Expr.toComplex (polar^axis*(if sine then Expr.sqrt polar else 1)) * amp;
    yieldTensors [out]

/-- The actual transition weight, polar vanishing order and phase index are
static parts of the scalar layout. The polynomial and phase data are shared. -/
def scalarPotential (s : PotentialSeries.ScalarLayout P) (time angle phase : ℤ) (sine : Bool) :
    TensorMap (RadialPrepared P) [C0] :=
  let char : TensorMap (RadialPrepared P) [C0,R0] :=
    tensorMap [_w,_t,_x,u,σ,_phase] => yieldTensors [u,σ]
  let coord : TensorMap (RadialPrepared P) [R0,R0,R0] :=
    tensorMap [_w,t,x,_u,_σ,v] => yieldTensors [t,x,v]
  (((radialSpline s 0 0).pairMaps (char.pipeMaps (character time angle))).pairMaps coord).pipeMaps
    (scalePotential s.lowOrder s.highOrder s.axisPower sine phase)

/-- Convert exactly from the plus, minus and axial components to Cartesian
real components. -/
def realComponents : TensorMap [C0,C0,C0] [Vec 3] :=
  tensorMap [p,n,z] =>
    letTensor out : Vec 3 := ∑ᵀ (i) over [p,n,z] =>
      δ[i,0]*(p.re+n.re)/2 + δ[i,1]*(p.im-n.im)/2 + δ[i,2]*z.re;
    yieldTensors [out]

def potentialTerm (s : PotentialSeries.Component → PotentialSeries.ScalarLayout P) (κ : PotentialSeries.Key) :
    TensorMap (RadialPrepared P) [Vec 3] :=
  let t := 2*κ.1.2-κ.1.1
  let m := κ.1.1*ProfileKey.azimuthOrder
  (((scalarPotential (s .plus) t (m+1) κ.2 true).pairMaps
      (scalarPotential (s .minus) t (m+(-1)) κ.2 true)).pairMaps
    (scalarPotential (s .axial) t (m+0) κ.2 false)).pipeMaps realComponents

def vectorPotential (c : PotentialEntry.ChartLayout P) (s : PotentialSeries.Layout P)
    (pick : PotentialSeries.KeyLayout P → PotentialSeries.Component → PotentialSeries.ScalarLayout P) :
    TensorMap (Query P) [Vec 3] :=
  (radialPrepared c).pipeMaps (sumVectors (fun κ => potentialTerm (pick (s.data κ)) κ)
    s.keys.toFinset.toList)

end
end AlpogeBuckmaster.Translation.PotentialEvaluation
