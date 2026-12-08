import Certificate.CellRows

namespace AlpogeBuckmaster.Translation.AssemblyElimination

open NumericalCertificates RealNode ComplexNode CellRows
open TensorMap (pipeMaps pairMaps)

/-- Strictly positive slack expresses entrywise nonnegativity of a finite table. -/
def weakTable (n : ℕ) : Certificate (Vec n) [R0] where
  premise := ⟨[[]], tensorMap [_w, ε] => yieldTensors [ε]⟩
  conclusion := ⟨[[n]], tensorMap [w, ε] =>
    letTensor margin : Vec n := ∑ᵀ (i) over [w[i], ε] => w + ε;
    yieldTensors [margin]⟩

/-- The same table tested without slack expresses strict positivity. -/
def positiveTable (n : ℕ) : Certificate (Vec n) [] where
  premise := ⟨[], tensorMap [_w] => yieldTensors []⟩
  conclusion := ⟨[[n]], tensorMap [w] => yieldTensors [w]⟩

def addSlack : TensorMap [R0, R0] [R0] := tensorMap [form, ε] =>
  letTensor margin : R0 := ∑ᵀ over [form, ε] => form + ε;
  yieldTensors [margin]

/-- A complex matrix tested on all vectors. The real part of the quadratic
form is the convention used by the cell residual. -/
def weakForm (n : ℕ) : Certificate (CMat n n) [R0, CVec n] where
  premise := ⟨[[]], tensorMap [_a, ε, _x] => yieldTensors [ε]⟩
  conclusion := ⟨[[]],
    let inputs : TensorMap [CMat n n, R0, CVec n] [CMat n n, CVec n] :=
      tensorMap [a, _ε, x] => yieldTensors [a, x]
    let slack : TensorMap [CMat n n, R0, CVec n] [R0] :=
      tensorMap [_a, ε, _x] => yieldTensors [ε]
    (((inputs.pipeMaps (gramMargin n)).pairMaps slack).pipeMaps addSlack)⟩

/-- The row weight must be strictly positive on every unit vector. -/
def positiveForm (n : ℕ) : Certificate (CMat n n) [CVec n] where
  premise := ⟨[], tensorMap [_a, _x] => yieldTensors []⟩
  conclusion := ⟨[[]], gramMargin n⟩

end AlpogeBuckmaster.Translation.AssemblyElimination
