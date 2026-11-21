import Translation.RealNode

namespace AlpogeBuckmaster.Translation.Offset
open NumericalCertificates RealNode

abbrev Cubes (k : Nat) : TensorTy := ⟨.real,[k,k,k]⟩
private def absR (v : Expr V .real) := Expr.sqrt (v^2)

/-- The two affine maps in IsOffsetExpansionEntry. With the frequency positive,
the period is its reciprocal. -/
def affine (k : Nat) : TensorMap [Vec k,R0,Vec k,Vec k,Mat k k] [R0,Vec k] :=
  tensorMap [q,centreFreq,tangentFreq,centreMult,tangentMult] =>
    letTensor fq : R0 := ∑ᵀ () over [q[i] as u,tangentFreq[i] as f] => u*f;
    letTensor mq : Vec k := ∑ᵀ (j) over [q[i] as u,tangentMult[i,j] as m] => u*m;
    letTensor frequency : R0 := ∑ᵀ () over [centreFreq[] as c,fq[] as a] => c+a;
    letTensor multiplier : Vec k := ∑ᵀ (j) over [centreMult[j] as c,mq[j] as a] => c+a;
    yieldTensors [frequency,multiplier]

/-- On i,l in Fin k, Euclidean division of l-i by k+1 is zero exactly when
i ≤ l. This selects each off-diagonal quadratic contribution once. -/
private def upper (k : Nat) (i l : Expr V .int) : Expr V .real :=
  Expr.toReal (Expr.delta ((l-i) / .integer (Int.ofNat (k+1))))

/-- The offsetSum of Appendix B. Off-diagonal coefficients already contain both
orders of the quadratic defect, as in quadraticCoefficient. -/
def sum (k : Nat) : TensorMap [Flags k, Vec k, Vec k, R0, Vec k, Vec k, Mat k k,
    Mat k k, Cubes k, Cubes k, R0, Vec k] [Vec k] :=
  tensorMap [adj,radius,scale,stiffRadius,centre,centreErr,linear,linearErr,
    quad,quadErr,farDefect,farAdjoint] =>
    letTensor rho : Vec k :=
      ∑ᵀ (i) over [adj[i] as a,radius[i] as r,scale[i] as s,stiffRadius[] as t] =>
        (1-Expr.toReal (Expr.delta a))*r + Expr.toReal (Expr.delta a)*(absR t/absR s);
    letTensor linearSum : Vec k :=
      ∑ᵀ (j) over [linear[j,i] as a,scale[j] as s,linearErr[j,i] as e,rho[i] as r] =>
        (absR (a-kronecker i j*s)+e)*r;
    letTensor quadSum : Vec k :=
      ∑ᵀ (j) over [quad[j,i,l] as a,quadErr[j,i,l] as e,rho[i] as r,rho[l] as s] =>
        upper k i l*(absR a+e)*r*s;
    letTensor value : Vec k :=
      ∑ᵀ (j) over [centre[j] as c,centreErr[j] as e,linearSum[j] as l,quadSum[j] as q,
        farDefect[] as f,farAdjoint[j] as a] => absR c+e+l+q+f*a;
    yieldTensors [value]

end AlpogeBuckmaster.Translation.Offset
