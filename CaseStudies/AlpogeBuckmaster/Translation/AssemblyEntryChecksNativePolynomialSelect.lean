import Translation.AssemblyCellBlocks
import Translation.TreeCandidateProgramTools
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open private coefficientCoord from Translation.AssemblyCellBlocks
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel

noncomputable section

/-- Fix the mode, tensor component and first exponent of a polynomial table. -/
def polynomialSlice {modes vars degree : ℕ}
    (i : Fin modes) (j : Fin 12) (u : Fin (degree+1)) :
    Values ⟨.complex,[modes,vars,12,degree+1,degree+1]⟩ (CMat vars (degree+1)) :=
  tensorMap [polynomial] =>
    letTensor slice : CMat vars (degree+1) :=
      ∑ᵀ (b,y) over [polynomial[h,b,c,x,y] as z] =>
        z * δ[h,.integer i.val] * δ[c,.integer j.val] * δ[x,.integer u.val];
    yieldTensors [slice]

theorem polynomialSlice_read {modes vars degree : ℕ}
    (i : Fin modes) (j : Fin 12) (u : Fin (degree+1))
    (w : Tensor ⟨.complex,[modes,vars,12,degree+1,degree+1]⟩)
    (b : Fin vars) (y : Fin (degree+1)) :
    TreeCandidate.Program.read (polynomialSlice i j u) w (pairCoord b y) =
      w (coefficientCoord i b j u y) := by
  change (∑ q : Coord [modes,vars,12,degree+1,degree+1],
    w q * gateC (q 0) i * gateC (q 2) j * gateC (q 3) u *
      gateC b (q 1) * gateC y (q 4)) = _
  rw [Fintype.sum_eq_single (coefficientCoord i b j u y)]
  · change w _ * gateC i i * gateC j j * gateC u u * gateC b b * gateC y y = _
    simp only [gateC_eq, ite_true, mul_one]
  · intro q other
    by_cases h0 : q 0 = i
    · by_cases h1 : b = q 1
      · by_cases h2 : q 2 = j
        · by_cases h3 : q 3 = u
          · have h4 : y ≠ q 4 := fun h => other (funext fun a => by
              fin_cases a
              · exact h0
              · exact h1.symm
              · exact h2
              · exact h3
              · exact h.symm)
            rw [gateC_eq y (q 4), ite_eq_right h4, mul_zero]
          · rw [gateC_eq (q 3) u, ite_eq_right h3, mul_zero, zero_mul, zero_mul]
        · rw [gateC_eq (q 2) j, ite_eq_right h2, mul_zero, zero_mul, zero_mul, zero_mul]
      · rw [gateC_eq b (q 1), ite_eq_right h1, mul_zero, zero_mul]
    · rw [gateC_eq (q 0) i, ite_eq_right h0, mul_zero, zero_mul, zero_mul, zero_mul, zero_mul]

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
