import Translation.AssemblyPotentialNativeCouplingColumnSchedule
import Translation.AssemblyPotentialNativeProfileProgram
import Translation.AssemblyPotentialNativeProfileMatrices

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Breakdown.CellReduction Assembly
open AssemblyGamma AssemblyRows
open CellReductionCredit (constant constant_eval)
open CellReductionPivot (binary Arithmetic)
open private altNumerator velocityIndex gradientIndex slot curlNumerator rationalColumn modelBilinColumn from Translation.AssemblyPotentialNativeCouplingColumnSchedule
open private modelBilinPoly from Translation.AssemblyPotentialNativeProfileMatrices
noncomputable section

private abbrev basisColumn (u : Fin 12) : ProfileVector := Pi.single u 1

private theorem altNumerator_cast (i j k : Fin 3) :
    (altNumerator i j k : ℂ) / 2 = (alternatingSymbol i j k : ℂ) := by
  simp [altNumerator, alternatingSymbol]

private theorem slot_cast (u t : Fin 12) :
    (slot u t : ℂ) = basisColumn u t := by
  by_cases h : t = u
  · subst t
    simp [slot, basisColumn]
  · simp [slot, h, basisColumn]

private theorem curlNumerator_cast (u : Fin 12) (i : Fin 3) :
    (curlNumerator u i : ℂ) / 2 = curlOfGrad (gradOf (basisColumn u)) i := by
  unfold curlNumerator curlOfGrad
  simp only [Int.cast_sum, Finset.sum_div, Int.cast_mul, gradOf]
  apply Finset.sum_congr rfl fun j _ => ?_
  apply Finset.sum_congr rfl fun l _ => ?_
  rw [← altNumerator_cast, ← slot_cast]
  simp only [gradientIndex]
  ring

private theorem rationalColumn_poly (num den : ℤ) (f : Column P d) (w : Tensor P) :
    columnPoly (rationalColumn num den f) w =
      ((num : ℂ) / (den : ℂ)) • columnPoly f w := by
  simp [rationalColumn, scaleColumn_poly, CellReductionPivot.binary_eval,
    Arithmetic.scalar, Algebra.smul_def]

private theorem modelBilinColumn_poly (S G : Fin 3 → Fin 3 → Column P d) (u v : Fin 12)
    (w : Tensor P) :
    columnPoly (modelBilinColumn S G u v) w =
      modelBilinPoly (fun i j => columnPoly (S i j) w) (fun i j => columnPoly (G i j) w)
        (basisColumn u) (basisColumn v) := by
  have strain (i j : Fin 3) :
      ((-(curlNumerator u i * curlNumerator v j) : ℤ) : ℂ) / 4 =
        -(curlOfGrad (gradOf (basisColumn u)) i *
          curlOfGrad (gradOf (basisColumn v)) j) := by
    rw [← curlNumerator_cast, ← curlNumerator_cast]
    push_cast
    ring
  have mixed (j l : Fin 3) :
      ((slot u (velocityIndex l) * curlNumerator v j : ℤ) : ℂ) / 2 =
        basisColumn u (velocityIndex l) * curlOfGrad (gradOf (basisColumn v)) j := by
    rw [← slot_cast, ← curlNumerator_cast]
    push_cast
    ring
  have gradient (i l n j : Fin 3) :
      ((altNumerator i l n * slot u (gradientIndex i j) * slot v (velocityIndex n) : ℤ) : ℂ) / 4 =
        (1 / 2 : ℂ) * (alternatingSymbol i l n * basisColumn u (gradientIndex i j) *
          basisColumn v (velocityIndex n)) := by
    rw [← altNumerator_cast, ← slot_cast, ← slot_cast]
    push_cast
    ring
  simp only [gradientIndex, velocityIndex] at mixed gradient
  simp only [modelBilinColumn, modelBilinPoly, addColumns_poly, sumColumns_poly,
    rationalColumn_poly, Int.cast_ofNat, gradientIndex, velocityIndex, gradOf, velOf]
  simp only [strain, mixed, gradient, neg_smul, Finset.sum_neg_distrib, Finset.smul_sum,
    smul_smul]

theorem couplingColumn_poly (S G : Fin 3 → Fin 3 → Column P d) (i j : Fin 12)
    (w : Tensor P) :
    columnPoly (couplingColumn S G i j) w =
      couplingMatrixPoly (fun i j => columnPoly (S i j) w) (fun i j => columnPoly (G i j) w) i j := by
  simp [couplingColumn, couplingMatrixPoly, rationalColumn_poly, addColumns_poly, modelBilinColumn_poly]

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
