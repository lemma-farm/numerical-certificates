import Translation.AssemblyPotentialNativeLocalColumnSchedule
import Translation.AssemblyPotentialNativeProfileMatrices

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus CellCalculusRecord
open AssemblyGamma AssemblyRows
open AssemblyRows.NativeBand (tableCoeff)
open private sum_pad from Translation.AssemblyGammaNativePin
noncomputable section

theorem localColumn_poly (f : CellLeaf.ModeField P) (i j : Fin 12) (w : Tensor P) :
    columnPoly (localColumn f i j) w =
      localCoefficientsPoly (CellLeaf.projected f.coefficients w) i j := by
  unfold columnPoly localCoefficientsPoly physical
  have h (u v : Fin (max f.dr f.dz + 1)) :
      MvPolynomial.C (tableCoeff (read (localColumn f i j) w) u v) * monomial u.val v.val =
        if hu : u.val < f.dr + 1 then
          if hv : v.val < f.dz + 1 then
            MvPolynomial.C (CellLeaf.projected f.coefficients w
              (EnergyLeaf.localCoeffCoord i j ⟨u.val,hu⟩ ⟨v.val,hv⟩)) * monomial u.val v.val
          else 0
        else 0 := by
    rw [tableCoeff, localColumn, NativeTensor.tabulate_eval]
    simp only [show pairCoord u v 0 = u from rfl, show pairCoord u v 1 = v from rfl]
    by_cases hu : u.val < f.dr + 1 <;> by_cases hv : v.val < f.dz + 1 <;>
      simp only [hu, hv, dite_true, dite_false, NativeTensor.entry_eval, rowRealMap_eval,
        CellReductionCredit.constant_eval, Int.cast_zero, Complex.ofReal_zero, map_zero, zero_mul] <;>
      rfl
  simp only [h]
  have inner (u : Fin (max f.dr f.dz + 1)) :
      (∑ v : Fin (max f.dr f.dz + 1), if hu : u.val < f.dr + 1 then
        if hv : v.val < f.dz + 1 then
          MvPolynomial.C (CellLeaf.projected f.coefficients w
            (EnergyLeaf.localCoeffCoord i j ⟨u.val,hu⟩ ⟨v.val,hv⟩)) * monomial u.val v.val
        else 0
      else 0) =
      if hu : u.val < f.dr + 1 then
        ∑ v : Fin (f.dz + 1), MvPolynomial.C (CellLeaf.projected f.coefficients w
          (EnergyLeaf.localCoeffCoord i j ⟨u.val,hu⟩ v)) * monomial u.val v.val
      else 0 := by
    by_cases hu : u.val < f.dr + 1
    · simp only [hu, dite_true]
      exact sum_pad (le_max_right f.dr f.dz) (fun v =>
        MvPolynomial.C (CellLeaf.projected f.coefficients w
          (EnergyLeaf.localCoeffCoord i j ⟨u.val,hu⟩ v)) * monomial u.val v.val)
    · simp [hu]
  simp only [inner]
  exact sum_pad (le_max_left f.dr f.dz) (fun u =>
    ∑ v : Fin (f.dz + 1), MvPolynomial.C (CellLeaf.projected f.coefficients w
      (EnergyLeaf.localCoeffCoord i j u v)) * monomial u.val v.val)

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
