import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode ComplexNode

def normalCombination (vel : Slot Γ (CMat count width)) (coef : Slot Γ (Vec count)) :
    Step Γ (CVec width) :=
  ∑ᵀ (a) over [coef[i] as c, vel[i,a] as v] => Expr.toComplex c * v

def normalFormula (radial : Bool) (degZero degOne right left combination : Slot Γ (CVec width))
    (level azi lo hi loTest hiTest : Slot Γ R0) : Step Γ (CVec width) :=
  ∑ᵀ (a) over [degZero[a] as u, degOne[a] as v, right[a] as w, left[a] as z, combination[a] as q,
      level, azi, lo, hi, loTest, hiTest] =>
    let mode := Expr.toComplex azi * Expr.pair 0 1
    if radial then -(Expr.toComplex (1/level)) * (u + mode * v)
        - Expr.toComplex hiTest * w + Expr.toComplex loTest * z + q
    else -(Expr.toComplex (hi*hiTest)) * w + Expr.toComplex (lo*loTest) * z + q - mode * v

def normalSquaredResidual (wanted computed : Slot Γ (CVec width)) (ε : Slot Γ R0) : Step Γ (Vec width) :=
  ∑ᵀ (a) over [wanted[a] as w, computed[a] as v, ε] =>
    let diff := w - v
    ε - (diff.re * diff.re + diff.im * diff.im)

/-- Check every component of the normal row against the same velocity and corner rows. -/
def normalResidual (width count : Nat) (radial : Bool) :
    TensorMap [CVec width, CVec width, CVec width, CVec width, CVec width, CMat count width, Vec count,
      R0, R0, R0, R0, R0, R0, R0] [Vec width] :=
  tensorMap [wanted, degZero, degOne, right, left, vel, coef, level, azi, lo, hi, loTest, hiTest, ε] =>
    letTensor combination : CVec width := normalCombination vel coef;
    letTensor computed : CVec width := normalFormula radial degZero degOne right left combination level azi lo hi loTest hiTest;
    letTensor residual : Vec width := normalSquaredResidual wanted computed ε;
    yieldTensors [residual]

end AlpogeBuckmaster.Translation.TreeRowReason
