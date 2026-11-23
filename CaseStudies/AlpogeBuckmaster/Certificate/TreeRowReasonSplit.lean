import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode
open ComplexNode (CMat CVec)

def tileWidth : TensorMap [R0,R0] [R0] :=
  tensorMap [lo,hi] =>
    letTensor width : R0 := ∑ᵀ over [lo,hi] => hi-lo;
    yieldTensors [width]

def tileJoin : TensorMap [R0,R0,R0] [R0] :=
  tensorMap [a,b,ε] =>
    letTensor residual : R0 := ∑ᵀ over [a,b,ε] => ε - |a-b|;
    yieldTensors [residual]

def tileSquare : TensorMap [R0] [R0] :=
  tensorMap [a] =>
    letTensor square : R0 := ∑ᵀ over [a] => a*a;
    yieldTensors [square]

/-- Optional real and imaginary addresses, with -1 denoting an omitted part. -/
def partMap (vars : Nat) (conjugate : Bool) (re im : ℤ) : TensorMap [] [CVec vars] :=
  tensorMap [] =>
    letTensor parts : CVec vars := ∑ᵀ (a) over [] =>
      Expr.pair (δ[a, .integer re]) (Expr.toReal (.integer (if conjugate then -1 else 1)) * δ[a, .integer im]);
    yieldTensors [parts]

def radialTileFlux (vars : Nat) : TensorMap [CVec vars,CVec vars,R0,R0] [CVec vars] :=
  tensorMap [lo,hi,level,test] =>
    letTensor flux : CVec vars := ∑ᵀ (a) over [lo[a],hi[a],level,test] => Expr.toComplex (-(test/level))*(hi-lo);
    yieldTensors [flux]

def horizontalTileFlux (vars : Nat) : TensorMap [CVec vars,CVec vars,CVec vars,R0,R0,R0] [CVec vars] :=
  tensorMap [lo,hi,first,test,linear,offset] =>
    letTensor flux : CVec vars := ∑ᵀ (a) over [lo[a],hi[a],first[a],test,linear,offset] =>
      Expr.toComplex (test/linear)*(first - Expr.toComplex offset*(hi-lo));
    yieldTensors [flux]

/-- A flux tile substitutes the flux vector only for its degree-zero datum. -/
def tileTerms (terms vars : Nat) (flux : Bool) : TensorMap [Vec terms, CMat terms vars, CVec vars] [CVec vars] :=
  tensorMap [coef,part,special] =>
    letTensor row : CVec vars := ∑ᵀ (a) over [coef[i] as c,part[i,a] as p,special[a] as f] =>
      Expr.toComplex c * (p + (Expr.fromInteger (.integer (if flux then 1 else 0)) .complex * δ[i,0]) * (f - p));
    yieldTensors [row]

/-- Sum the tile rows and apply the sign of the actual key evaluation. -/
def sumTiles (tiles vars : Nat) : TensorMap [CMat tiles vars,R0] [CVec vars] :=
  tensorMap [tile,sign] =>
    letTensor total : CVec vars := ∑ᵀ (a) over [tile[j,a]] => tile;
    letTensor signed : CVec vars := ∑ᵀ (a) over [total[a],sign] => Expr.toComplex sign * total;
    yieldTensors [signed]

end AlpogeBuckmaster.Translation.TreeRowReason
