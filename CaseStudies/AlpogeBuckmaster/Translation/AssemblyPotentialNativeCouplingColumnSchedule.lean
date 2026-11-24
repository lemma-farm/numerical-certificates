import Translation.AssemblyPotentialNativeProfileProgram

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Breakdown.CellReduction Assembly
open AssemblyGamma AssemblyRows
open CellReductionCredit (constant constant_eval)
open CellReductionPivot (binary Arithmetic)
noncomputable section

private def altNumerator (i j k : Fin 3) : ℤ :=
  ((i.val : ℤ) - j.val) * ((j.val : ℤ) - k.val) * ((k.val : ℤ) - i.val)

private def velocityIndex (i : Fin 3) : Fin 12 := ⟨9 + i.val, by omega⟩
private def gradientIndex (i j : Fin 3) : Fin 12 := ⟨3 * i.val + j.val, by omega⟩
private def slot (u t : Fin 12) : ℤ := if t = u then 1 else 0

private def curlNumerator (u : Fin 12) (i : Fin 3) : ℤ :=
  ∑ j : Fin 3, ∑ l : Fin 3, altNumerator i j l * slot u (gradientIndex l j)

private def rationalColumn (num den : ℤ) (f : Column P d) : Column P d :=
  scaleColumn (rowRealMap (binary .div (constant num) (constant den))) f

private def modelBilinColumn (S G : Fin 3 → Fin 3 → Column P d) (u v : Fin 12) :
    Column P d :=
  let strain := sumColumns fun i : Fin 3 => sumColumns fun j : Fin 3 =>
    rationalColumn (-(curlNumerator u i * curlNumerator v j)) 4 (S i j)
  let mixed := sumColumns fun j : Fin 3 => sumColumns fun l : Fin 3 =>
    rationalColumn (slot u (velocityIndex l) * curlNumerator v j) 2 (G j l)
  let gradient := sumColumns fun i : Fin 3 => sumColumns fun l : Fin 3 =>
    sumColumns fun n : Fin 3 => sumColumns fun j : Fin 3 =>
      rationalColumn (altNumerator i l n * slot u (gradientIndex i j) * slot v (velocityIndex n)) 4 (G j l)
  addColumns (addColumns strain mixed) gradient

/-- Apply the symmetrized model coupling to the original strain and
vorticity-gradient coefficient fields. -/
def couplingColumn (S G : Fin 3 → Fin 3 → Column P d) (i j : Fin 12) : Column P d :=
  rationalColumn 1 2 (addColumns (modelBilinColumn S G j i) (modelBilinColumn S G i j))


end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
