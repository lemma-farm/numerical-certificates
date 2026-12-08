import PaperDefinitions

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open Assembly CellCalculus Matrix
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

private def topWeight (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (d : ((R.layouts K).layout ι.1).Datum) : ℝ :=
  match d with
  | .inl (_, _, b, j, l) =>
      let Q := ((R.layouts K).layout ι.1).degCoef
      if b = 0 ∧ Q ≤ j.val + 1 then (radialEigen (D.mesh.box K) Q)⁻¹
      else if b = 2 ∧ j.val + 1 ≤ Q ∧ Q ≤ l.val + 1 then (heightEigen (D.mesh.box K) Q)⁻¹
      else 0
  | .inr _ => 0

private def cellTopWeight (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (d : CellVars D R K) : ℝ :=
  match d with
  | .inl (.inl ⟨κ, a⟩) => if h : κ = ι then topWeight (R := R) K ι (h ▸ a) else 0
  | _ => 0

/-- The finite diagonal block for low-strain coefficients in the top radial
degree and the remaining top height degree of one resolved mode. -/
def topBlock (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    Matrix (CellVars D R K) (CellVars D R K) ℂ := by
  classical
  exact .diagonal fun d => (cellTopWeight (R := R) K ι d : ℂ)

private theorem diagonal_value {V : Type} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (x : V → ℂ) :
    quadFormValue (.diagonal (fun d => (w d : ℂ))) x = ∑ d, w d * ‖x d‖ ^ 2 := by
  unfold quadFormValue
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro d _
  change (star (x d) * ((w d : ℂ) * x d)).re = _
  rw [mul_left_comm, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.sq_norm]

private theorem topWeight_value (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (x : CellVars D R K → ℂ) :
    (∑ d, topWeight (R := R) K ι d * ‖restrictData D R K ι x d‖ ^ 2) =
      topValue D R K ι x := by
  unfold topValue
  rw [Fintype.sum_sum_type]
  simp only [topWeight, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_three]
  simp only [true_and, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, false_and,
    ite_false, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib,
    CellDatum.lowStrain]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  split_ifs <;> ring

theorem topBlock_value (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (x : CellVars D R K → ℂ) :
    quadFormValue (topBlock K ι) x = topValue D R K ι x := by
  classical
  rw [topBlock, diagonal_value]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [cellTopWeight, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single ι]
  · simpa only [dite_eq_left, restrictData] using topWeight_value K ι x
  · intro κ _ hn
    simp [hn]
  · simp

theorem topBlock_pressure_zero (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (d : CellVar D.mesh K (R.layouts K))
    (h : isPressureDatum ((R.layouts K).layout d.1.1) d.2 = true)
    (j : CellVars D R K) :
    topBlock K ι (Sum.inl (Sum.inl d)) j = 0 ∧ topBlock K ι j (Sum.inl (Sum.inl d)) = 0 := by
  classical
  have hz : cellTopWeight (R := R) K ι (Sum.inl (Sum.inl d)) = 0 := by
    obtain ⟨κ, a⟩ := d
    change (if he : κ = ι then topWeight (R := R) K ι (he ▸ a) else 0) = 0
    split_ifs with he
    · subst κ
      cases a with
      | inl z => cases h
      | inr z => rfl
    · rfl
  by_cases e : Sum.inl (Sum.inl d) = j
  · subst j
    simp [topBlock, hz]
  · simp [topBlock, diagonal_apply_ne, e, Ne.symm e]

end
end AlpogeBuckmaster.Translation.AssemblyElimination
