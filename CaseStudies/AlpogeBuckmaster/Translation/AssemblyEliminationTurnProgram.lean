import Translation.AssemblyEliminationPolynomialProgram
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open NumericalCertificates TreeCandidate.Program CellPolynomials
open Breakdown.CertCell Assembly Matrix
noncomputable section

private def inverseNumerator (n : ℤ) : Matrix (Fin 3) (Fin 3) (ℤ × ℤ) :=
  !![(0,n), (1,0), (0,0); (-1,0), (0,n), (0,0); (0,0), (0,0), (0,-n)]

private def inverseDenominator (n : ℤ) (j : Fin 3) : ℤ :=
  if j = 2 then n^2 else 1 - n^2

private def inverseTable (n : ℤ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => let v := inverseNumerator n i j
    (⟨v.1, v.2⟩ : ℂ) / (inverseDenominator n j : ℂ)

theorem inverseTable_eq (n : ℤ) (nonzero : n ≠ 0) (turn : n^2 ≠ 1) :
    inverseTable n = (turnMatrix n)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  have nh : (n : ℂ) ≠ 0 := by exact_mod_cast nonzero
  have dh : (1 : ℂ) - (n : ℂ)^2 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast turn.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, turnMatrix, inverseTable, inverseNumerator,
      inverseDenominator] <;>
    field_simp [nh, dh] <;> ring_nf
  all_goals try simp [show (⟨0,0⟩ : ℂ) = 0 from rfl, nh, dh]
  all_goals apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

private def literalQuotient (re im d : ℤ) : Values P C0 :=
  tensorMap [_w] =>
    letTensor z : C0 := ∑ᵀ over [] =>
      Expr.pair (Expr.toReal (.integer re) / Expr.toReal (.integer d))
        (Expr.toReal (.integer im) / Expr.toReal (.integer d));
    yieldTensors [z]

/-- A static azimuth code supplies the required conjugated inverse entry. -/
def turnInverseConj (n : ℤ) (i j : Fin 3) : Values P C0 :=
  let v := inverseNumerator n i j
  literalQuotient v.1 (-v.2) (inverseDenominator n j)

theorem turnInverseConj_at (n : ℤ) (nonzero : n ≠ 0) (turn : n^2 ≠ 1)
    (i j : Fin 3) (w : Tensor P) (o : Coord []) :
    TreeCandidate.Program.read (turnInverseConj n i j) w o = star ((turnMatrix n)⁻¹ i j) := by
  rw [← inverseTable_eq n nonzero turn]
  let a := inverseNumerator n i j
  let d := inverseDenominator n j
  change (⟨(a.1 : ℝ) / (d : ℝ), (-(a.2 : ℤ) : ℝ) / (d : ℝ)⟩ : ℂ) =
    star ((⟨a.1,a.2⟩ : ℂ) / (d : ℂ))
  rw [star_div₀]
  change _ = (⟨a.1,-(a.2 : ℝ)⟩ : ℂ) / (d : ℂ)
  exact Complex.ext (by simp) (by simp)

end
end AlpogeBuckmaster.Translation.AssemblyElimination
