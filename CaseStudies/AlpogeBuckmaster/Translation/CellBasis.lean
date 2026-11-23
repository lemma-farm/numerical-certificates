import Auxiliary.CellBasisChecks
import Auxiliary.CellBasisUnique
import Translation.CellCalculusBases
import Translation.EnergyLeafBasis

namespace AlpogeBuckmaster.Translation.CellBasis
open NumericalCertificates RealNode EnergyLeaf Polynomial MeasureTheory
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.Reduction
open private axisPairing_integral axisFactor axisValue from Translation.EnergyLeafLowSlots
open private lineWeight_positive from Translation.CellCalculusBases
noncomputable section

def rowPoly (c : Tensor (BasisCoefficients q)) (i : Fin (q+1)) : Polynomial ℝ :=
  ∑ k : Fin (q+1), Polynomial.monomial k.val (c (pairCoord i k))

theorem rowPoly_coeff (c : Tensor (BasisCoefficients q)) (i : Fin (q+1)) (n : ℕ) :
    (rowPoly c i).coeff n = if h : n < q+1 then c (pairCoord i ⟨n,h⟩) else 0 := by
  simp only [rowPoly, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  by_cases h : n < q+1
  · let j : Fin (q+1) := ⟨n,h⟩
    rw [dite_eq_left h, Finset.sum_eq_single j]
    · simp [j]
    · intro k _ hk
      have ne : k.val ≠ n := fun e => hk (Fin.ext e)
      simp [ne]
    · simp
  · have z (k : Fin (q+1)) : k.val ≠ n := by omega
    simp [h, z]

theorem rowPoly_eval (c : Tensor (BasisCoefficients q)) (i : Fin (q+1)) (x : ℝ) :
    (rowPoly c i).eval x = axisValue c i x := by
  simp [rowPoly, Polynomial.eval_finsetSum, axisValue]

theorem rowPoly_pair (c : Tensor (BasisCoefficients q)) {lo hi : ℝ} (order : lo ≤ hi)
    (t : ℕ) (i j : Fin (q+1)) :
    polyPair (fun x => x^t) lo hi (rowPoly c i) (rowPoly c j) = axisPairing c lo hi t i j (0 : Fin 1) := by
  rw [← axisPairing_integral c order t i j (0 : Fin 1)]
  simp only [axisFactor, polyPair, rowPoly_eval, Fin.val_zero, zero_add]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  ring

theorem rowPoly_canonical {c : Tensor (BasisCoefficients q)} {lo hi : ℝ} {t : ℕ}
    (order : lo < hi) (pos : ∀ x ∈ Set.Ioo lo hi, 0 < x^t) (h : Checked c t lo hi)
    (j : Fin (q+1)) : rowPoly c j = orthoFamily (fun x => x^t) lo hi j := by
  have leading (i : Fin (q+1)) : 0 < (rowPoly c i).coeff i := by
    simpa [rowPoly_coeff, i.isLt] using h.diagonal i
  apply CellCalculusLayout.orthoFamily_unique (by fun_prop) order pos _ _ leading _ j
  · intro i
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (leading i).ne'
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [rowPoly_coeff]
    split_ifs with hfit
    · exact h.upper i ⟨n,hfit⟩ hn
    · rfl
  · intro i j
    exact (rowPoly_pair c order.le t i j).trans (h.gram i j)

/-- The radial row uses the cylindrical measure at the axis. At all other
cells and on the height coordinate the measure is ordinary length. -/
theorem matches_canonical (b : BasisTables (q+1)) (K : CellBox) (hK : IsCellBox K)
    (radial : Checked b.radial (if K.r₁ = 0 then 1 else 0) K.r₁ K.r₂)
    (height : Checked b.height 0 K.z₁ K.z₂) : b.Matches (canonicalBases K) := by
  have weight : (fun x : ℝ => x^(if K.r₁ = 0 then 1 else 0 : ℕ)) = K.lineWeight := by
    funext x
    by_cases axis : K.r₁ = 0 <;> simp [CellBox.lineWeight,axis]
  have uniform : (fun x : ℝ => x^(0 : ℕ)) = fun _ => 1 := by funext x; exact pow_zero x
  constructor
  · intro i j _
    have poly := rowPoly_canonical hK.r_order.2 (fun x hx =>
      show 0 < (fun r : ℝ => r^(if K.r₁ = 0 then 1 else 0 : ℕ)) x from
        weight ▸ lineWeight_positive K x hx) radial i
    rw [weight] at poly
    simpa only [rowPoly_coeff, dite_eq_left j.isLt, canonicalBases] using
      congrArg (fun p : Polynomial ℝ => p.coeff j) poly
  · intro i j _
    have poly := rowPoly_canonical hK.z_order.2 (fun x _ => by simp) height i
    rw [uniform] at poly
    simpa only [rowPoly_coeff, dite_eq_left j.isLt, canonicalBases] using
      congrArg (fun p : Polynomial ℝ => p.coeff j) poly

end
end AlpogeBuckmaster.Translation.CellBasis
