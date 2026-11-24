import Certificate.ComplexNode
import Certificate.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeBand

open NumericalCertificates ComplexNode TreeCandidate.Program

abbrev CoefficientTable (d : ℕ) := CMat (d + 1) (d + 1)

/-- Conjugate the first polynomial and convolve the reference exponents on both axes. -/
def conjugateConvolution (d e : ℕ) :
    TensorMap [CoefficientTable d, CoefficientTable e] [CoefficientTable (d + e)] :=
  tensorMap [left, right] =>
    letTensor product : CoefficientTable (d + e) :=
      ∑ᵀ (i,j) over [left[p,q] as a, right[r,s] as b] =>
        Expr.pair a.re (-a.im) * b * δ[i,p+r] * δ[j,q+s];
    yieldTensors [product]

/-- Coefficients outside the supplied table's declared degree are zero. -/
def extendCoefficients (d out : ℕ) :
    TensorMap [CoefficientTable d] [CoefficientTable out] :=
  tensorMap [coef] =>
    letTensor extended : CoefficientTable out := ∑ᵀ (i,j) over [coef[i,j] as a] => a;
    yieldTensors [extended]

def subtractCoefficients (d : ℕ) :
    TensorMap [CoefficientTable d, CoefficientTable d] [CoefficientTable d] :=
  tensorMap [left, right] =>
    letTensor difference : CoefficientTable d := ∑ᵀ (i,j) over [left[i,j] as a, right[i,j] as b] => a - b;
    yieldTensors [difference]

abbrev Coefficients (P : TensorTy) (d : ℕ) := Values P (CoefficientTable d)

/-- The first model and test factors carry the positive sign. -/
def signedTerm (plusModel plusTest minusModel minusTest : Coefficients P d) :
    Coefficients P (d + d) :=
  let plus := (plusModel.pairMaps plusTest).pipeMaps (conjugateConvolution d d)
  let minus := (minusModel.pairMaps minusTest).pipeMaps (conjugateConvolution d d)
  (plus.pairMaps minus).pipeMaps (subtractCoefficients (d+d))

def strainTerm (a b : Fin 3) (velocity tests : Fin 3 → Coefficients P d) :
    Coefficients P (d + d) :=
  signedTerm (velocity b) (tests a) (velocity a) (tests b)

def cycleNext (a : Fin 3) : Fin 3 :=
  ⟨(a.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

def cycleLast (a : Fin 3) : Fin 3 :=
  ⟨(a.val + 2) % 3, Nat.mod_lt _ (by decide)⟩

def velocityTerm (a : Fin 3) (vorticity tests : Fin 3 → Coefficients P d) :
    Coefficients P (d + d) :=
  signedTerm (vorticity (cycleLast a)) (tests (cycleNext a))
    (vorticity (cycleNext a)) (tests (cycleLast a))

/-- All twelve slots use the stored velocity, vorticity, and test coefficient maps. -/
def crossTerm (j : Fin 12) (velocity vorticity tests : Fin 3 → Coefficients P d) :
    Coefficients P (d + d) :=
  if h : j.val < 9 then
    strainTerm ⟨j.val / 3, by omega⟩ ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ velocity tests
  else velocityTerm ⟨j.val - 9, by omega⟩ vorticity tests

/-- Form the residual on the common output degree even when the stored and computed degrees differ. -/
def bandResidual (j : Fin 12) (stored : Coefficients P b)
    (velocity vorticity tests : Fin 3 → Coefficients P d) :
    Coefficients P (max b (d + d)) :=
  let out := max b (d+d)
  let observed := stored.pipeMaps (extendCoefficients b out)
  let computed := (crossTerm j velocity vorticity tests).pipeMaps (extendCoefficients (d+d) out)
  (observed.pairMaps computed).pipeMaps (subtractCoefficients out)

end AlpogeBuckmaster.Translation.AssemblyRows.NativeBand
