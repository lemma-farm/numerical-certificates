import Certificate.WeightEnclosureBounds
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode

/-- Cartesian radius, axial coordinate, compact radial coordinate,
height ratio and its reflection, and the value at the origin. -/
def boundCoordinates (length origin : Fin width) : TensorMap [CVec width,Vec 3] [R0,R0,R0,R0,R0,R0] :=
  tensorMap [w,y] =>
    letTensor L : R0 := CellRows.endpoint w length.val;
    letTensor atZero : R0 := CellRows.endpoint w origin.val;
    letTensor square : R0 := ShiftEnclosure.normSq y;
    letTensor r : R0 := ∑ᵀ over [square] => Expr.sqrt square;
    letTensor z : R0 := ∑ᵀ over [y[i] as a] => δ[i,2]*a;
    letTensor t : R0 := ∑ᵀ over [r,L] => r/(r+L);
    letTensor x : R0 := ∑ᵀ over [z,r] => z/r;
    letTensor negX : R0 := ∑ᵀ over [x] => -x;
    yieldTensors [r,z,t,x,negX,atZero]

def boundPower (a : Expr V .real) : ℤ → Expr V .real
  | .ofNat n => a^n
  | .negSucc n => 1/(a^(n+1))

private def posFlag (a : Expr V .real) : Expr V .real := (|a|+a)/(2*|a|)

private def zeroFlag (a : Expr V .real) : Expr V .real := 1-a/a

def boundValueExpr (power decay : ℤ) (r z t origin upper lower : Expr V .real) : Expr V .real :=
  let plane := posFlag z*upper + posFlag (-z)*lower + zeroFlag z*((upper+lower-|upper-lower|)/2)
  zeroFlag r*origin + (1-zeroFlag r)*boundPower t power*(boundPower (1-t) decay*plane)

/-- Select the upper/lower value at either side of the plane, their minimum
on the plane, and the chart's prescribed value at the origin. -/
def combineChartBound (power decay : ℤ) : TensorMap [R0,R0,R0,R0,R0,R0] [R0] :=
  tensorMap [r,z,t,origin,upper,lower] =>
    letTensor result : R0 := ∑ᵀ over [r,z,t,origin,upper,lower] =>
      boundValueExpr power decay r z t origin upper lower;
    yieldTensors [result]

end AlpogeBuckmaster.Translation.WeightEnclosure
