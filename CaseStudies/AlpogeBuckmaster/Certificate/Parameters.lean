import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.Parameters
open NumericalCertificates RealNode

private def absR (a : Expr V .real) := Expr.sqrt (a ^ 2)
private def minimum (a b : Expr V .real) := (a + b - absR (a - b)) / 2
private def maximum (a b : Expr V .real) := (a + b + absR (a - b)) / 2

def projectNorm (a : Slot Γ (Flags k)) (s z : Slot Γ (Vec k)) : Step Γ R0 :=
  ∑ᵀ () over [a[i] as flag, s[i] as v, z[i] as u] =>
    Expr.toReal (Expr.delta flag) * (v * u)^2

def projectShrink (radius normSq : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ () over [radius[] as r, normSq[] as n] => r / maximum r (Expr.sqrt n)

def projectPoint (a : Slot Γ (Flags k)) (r z : Slot Γ (Vec k)) (shrink : Slot Γ R0) :
    Step Γ (Vec k) :=
  ∑ᵀ (i) over [a[i] as flag, r[i] as rad, z[i] as u, shrink[] as t] =>
    (1 - Expr.toReal (Expr.delta flag)) * maximum (-rad) (minimum rad u) +
      Expr.toReal (Expr.delta flag) * (t*u)

/-- Parametrize the closed parameter box and weighted ball using an unrestricted
real test vector. The scalar and indexed sign conditions require nonnegative radii
and nonzero scales. At stiffRadius = 0 total division sends the stiff part to zero. -/
def project (k : Nat) :
    TensorMap [Flags k, Vec k, Vec k, R0, Vec k] [Vec k] :=
  tensorMap [adjoint, radius, scale, stiffRadius, z] =>
    letTensor normSq : R0 := projectNorm adjoint scale z;
    letTensor shrink : R0 := projectShrink stiffRadius normSq;
    letTensor q : Vec k := projectPoint adjoint radius z shrink;
    yieldTensors [q]

private def onAdjoint (flags : Slot Γ (Flags k)) (values : Slot Γ (Vec k))
    (ε : Slot Γ R0) : Step Γ (Vec k) :=
  ∑ᵀ (i) over [flags[i] as a, values[i] as v, ε[] as e] =>
    e + (1 - Expr.toReal (Expr.delta a)) * v

/-- Indexed sign conditions and frame invertibility. The witness supplies an
inverse matrix. A square real matrix with a right inverse is invertible. -/
def indexed (k : Nat) :
    TensorMap [Flags k, Vec k, Vec k, Vec k, Vec k, Vec k, Mat k k, Mat k k, R0]
      [Vec k, Vec k, Vec k, Vec k, Vec k, Mat k k] :=
  tensorMap [adjoint, radius, scale, adjointL2, adjointDefect, adjointQuad, frame, inverse, ε] =>
    letTensor radiusNonneg : Vec k := onAdjoint adjoint radius ε;
    letTensor l2Nonneg : Vec k := onAdjoint adjoint adjointL2 ε;
    letTensor defectNonneg : Vec k := onAdjoint adjoint adjointDefect ε;
    letTensor quadNonneg : Vec k := onAdjoint adjoint adjointQuad ε;
    letTensor scaleNonzero : Vec k := ∑ᵀ (i) over [scale[i] as v] => v ^ 2;
    letTensor product : Mat k k :=
      ∑ᵀ (i,j) over [frame[i,h] as a, inverse[h,j] as b] => a * b;
    letTensor inverseEq : Mat k k :=
      ∑ᵀ (i,j) over [product[i,j] as p, ε[] as e] => e - absR (p - kronecker i j);
    yieldTensors [radiusNonneg, l2Nonneg, defectNonneg, quadNonneg, scaleNonzero, inverseEq]

/-- The stiff operator norm bound on an arbitrary x. The transpose orientation
matches the paper's inner sum over the first frame index. -/
def stiffNorm (k : Nat) :
    TensorMap [Flags k, Mat k k, R0, Vec k, R0] [R0] :=
  tensorMap [adjoint, frame, bound, x, ε] =>
    letTensor image : Vec k := ∑ᵀ (j) over [frame[i,j] as a, x[i] as u] => a * u;
    letTensor stiffSq : R0 :=
      ∑ᵀ () over [adjoint[j] as a, image[j] as v] => Expr.toReal (Expr.delta a) * v ^ 2;
    letTensor xSq : R0 := ∑ᵀ () over [x[i] as u] => u ^ 2;
    letTensor margin : R0 :=
      ∑ᵀ () over [bound[] as b, xSq[] as z, stiffSq[] as s, ε[] as e] => b ^ 2 * z - s + e;
    yieldTensors [margin]

/-- Algebraic part of the offset check at q. The multiplier input must be
evaluated at that same parameter when composing this map with the field decoder. -/
def stiffOffset (k : Nat) :
    TensorMap [Flags k, Mat k k, Vec k, Vec k, Vec k, R0, R0] [R0] :=
  tensorMap [adjoint, frame, multiplier, scale, q, bound, ε] =>
    letTensor image : Vec k :=
      ∑ᵀ (j) over [frame[i,j] as a, multiplier[i] as m] => a * m;
    letTensor offsetSq : R0 :=
      ∑ᵀ () over [adjoint[j] as a, image[j] as v, scale[j] as s, q[j] as p] =>
        Expr.toReal (Expr.delta a) * (v - s * p) ^ 2;
    letTensor margin : R0 :=
      ∑ᵀ () over [offsetSq[] as z, bound[] as b, ε[] as e] => b - Expr.sqrt z + e;
    yieldTensors [margin]

end AlpogeBuckmaster.Translation.Parameters
