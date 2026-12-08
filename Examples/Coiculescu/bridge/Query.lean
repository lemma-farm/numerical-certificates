import bridge.Coefficients

namespace NonUniqueEuler.Verify.Contract.Query

open NumericalCertificates
open scoped NumericalCertificates

abbrev Data : TensorTy := ⟨.complex, [6]⟩
abbrev R0 : TensorTy := ⟨.real, []⟩
abbrev C0 : TensorTy := ⟨.complex, []⟩
abbrev Tests := [R0, R0]

def field {Γ} (w : Slot Γ Data) (i : Fin 6) : Step Γ C0 :=
  ∑ᵀ over [w[j] as x] => δ[j, .integer i.val] * x

/-- The unit interval parametrization saturates outside [0,1]. -/
def clip {V} (x : Expr V .real) : Expr V .real := (x.magnitude - (x - 1).magnitude + 1) / 2

def point {V} (a b : Expr V .complex) (t : Expr V .real) : Expr V .complex :=
  .pair (a.re + (b.re - a.re) * (clip t - clip (t - 2)))
    (a.im + (b.im - a.im) * (clip (t - 1) - clip (t - 3)))

def sample {Γ} (a b : Slot Γ C0) (seed : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [a, b, seed] => a.re + (b.re - a.re) * clip seed

def boundary {Γ} (a b : Slot Γ C0) (t : Slot Γ R0) : Step Γ C0 :=
  ∑ᵀ over [a, b, t] => point a b t

def positiveLower {Γ} (lo : Slot Γ C0) : Step Γ R0 :=
  ∑ᵀ over [lo] => lo.re

def margin {Γ} (imaginary upper : Bool) (z bound : Slot Γ C0) : Step Γ R0 :=
  ∑ᵀ over [z, bound] =>
    let diff := if imaginary then z.im - bound.im else z.re - bound.re
    CoefficientContract.closedMargin (if upper then -diff else diff)

/-- On the prescribed contour segment, every spectral parameter lies inside
the supplied complex rectangle in the open right half-plane. The first probe
parametrizes the segment and the second gates the premise. A junction uses the
same vertex for both contour parameters. -/
def certificate : Certificate Data Tests where
  premise := ⟨[[]], tensorMap [_w, _seed, ε] => yieldTensors [ε]⟩
  conclusion := ⟨[[], [], [], [], []], tensorMap [w, seed, _ε] =>
    letTensor a : C0 := field w 0;
    letTensor b : C0 := field w 1;
    letTensor start : C0 := field w 2;
    letTensor stop : C0 := field w 3;
    letTensor lo : C0 := field w 4;
    letTensor hi : C0 := field w 5;
    letTensor t : R0 := sample start stop seed;
    letTensor z : C0 := boundary a b t;
    letTensor positive : R0 := positiveLower lo;
    letTensor left : R0 := margin false false z lo;
    letTensor right : R0 := margin false true z hi;
    letTensor bottom : R0 := margin true false z lo;
    letTensor top : R0 := margin true true z hi;
    yieldTensors [positive, left, right, bottom, top]⟩

end NonUniqueEuler.Verify.Contract.Query
