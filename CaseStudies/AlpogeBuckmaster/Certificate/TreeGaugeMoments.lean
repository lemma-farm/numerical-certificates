import Certificate.TreeGaugeKeys

namespace AlpogeBuckmaster.Translation.TreeGauge
open NumericalCertificates RealNode

/-- Use extra = 1 for a face test and extra = 2 for its radial moment.
Coefficients beyond the degree of an individual test are padded with zeros. -/
def primitive (rows width extra : ℕ) : TensorMap [Mat rows width,Vec rows] [Vec rows] :=
  tensorMap [coef,bound] =>
    letTensor value : Vec rows := ∑ᵀ (r) over [coef[r,j] as a,bound[r] as u] =>
      let n := j + .integer extra
      a * u^(NatExpr.ofInt n) / Expr.toReal n;
    yieldTensors [value]

/-- The incidence identity is tested with the same weight used for the
strict nonzero check. -/
def incidenceChecks (classes : ℕ) :
    TensorMap [Mat classes classes,Vec classes,Mat classes classes,R0]
      [Vec classes,Mat classes classes] :=
  tensorMap [dir,weight,incidence,ε] =>
    letTensor valid : Vec classes := ∑ᵀ (e) over [weight[e] as w] => |w|;
    letTensor equal : Mat classes classes := ∑ᵀ (e,c) over
      [dir[e,c] as d,weight[e] as w,incidence[e,c] as p,ε] => ε - |d-w*p|;
    yieldTensors [valid,equal]

/-- Check that the total gauge direction reproduces the constant-pressure
moment on each zero-mode pressure row. -/
def coverChecks (rows classes : ℕ) : TensorMap [Mat rows classes,Vec rows,R0] [Vec rows] :=
  tensorMap [dir,unit,ε] =>
    letTensor total : Vec rows := ∑ᵀ (r) over [dir[r,c] as d] => d;
    letTensor equal : Vec rows := ∑ᵀ (r) over [total[r] as t,unit[r] as u,ε] => ε - |t-u|;
    yieldTensors [equal]

end AlpogeBuckmaster.Translation.TreeGauge
