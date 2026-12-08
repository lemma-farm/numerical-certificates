import PaperDefinitions

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open Breakdown.CertCell Assembly CellCalculus Matrix
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}

abbrev RangeColumn (T : TreeEntry D R) (K : Fin D.mesh.count) :=
  T.Slaved ⊕ (Fin T.gauge.count × Bool) ⊕ (D.mesh.resolved K × Bool) ⊕ (CellVars D R K × Bool)

private def phase (b : Bool) : ℂ := if b then Complex.I else 1
private def part (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

private theorem sum_parts (a z : ℂ) : (∑ b : Bool, phase b * a * (part b z : ℂ)) = z * a := by
  rw [Fintype.sum_bool]
  simp only [phase, part, Bool.false_eq_true, ite_true, ite_false, one_mul]
  calc
    _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * a := by ring
    _ = _ := by rw [Complex.re_add_im]

private def isRow (W : RowEntry D R T) (K : Fin D.mesh.count) : CellVars D R K → Prop
  | .inl (.inl d) => ¬ (W.reason K d).IsUnused
  | _ => False

private def allowsImaginary (v : CellVars D R K) : Bool :=
  match v with
  | .inl _ => true
  | .inr _ => false

/-- The paper's row variables are real. Gauge, pressure, unused cell coordinates
and ports have independent real and imaginary columns. -/
def rowRangeMatrixWithHead (W : RowEntry D R T) (K : Fin D.mesh.count)
    (head : (ℤ × ℤ) → CellVars D R K → ℂ) : Matrix (CellVars D R K) (RangeColumn T K) ℂ := by
  classical
  exact fun v c => if isRow W K v then
    match v, c with
    | .inl (.inl d), .inl a => W.rowVec K d a
    | _, .inr (.inl (i,b)) => phase b * T.gaugeDir K i v
    | _, .inr (.inr (.inl (ι,b))) => phase b * head ι.1 v
    | _, _ => 0
  else
    match c with
    | .inr (.inr (.inr (u,b))) =>
      if u = v ∧ (!b || allowsImaginary v) then phase b else 0
    | _ => 0

def rowRangeMatrix (W : RowEntry D R T) (K : Fin D.mesh.count) :
    Matrix (CellVars D R K) (RangeColumn T K) ℂ :=
  rowRangeMatrixWithHead W K (headUnit D R K)

private def rowRangeArgs (K : Fin D.mesh.count) (x : CellVars D R K → ℂ) (y : T.Slaved → ℝ)
    (β : Fin T.gauge.count → ℂ) (γ : ℤ × ℤ → ℂ) : RangeColumn T K → ℝ
  | .inl a => y a
  | .inr (.inl (i,b)) => part b (β i)
  | .inr (.inr (.inl (ι,b))) => part b (γ ι.1)
  | .inr (.inr (.inr (u,b))) => part b (x u)

private theorem rowVec_sum (W : RowEntry D R T) (K : Fin D.mesh.count)
    (d : CellVar D.mesh K (R.layouts K)) (y : T.Slaved → ℝ) :
    letI := T.slavedFintype
    (∑ a, W.rowVec K d a * (y a : ℂ)) = W.rowValue K d y := by
  classical
  let _ : Fintype T.Slaved := T.slavedFintype
  unfold RowEntry.rowVec RowEntry.rowValue
  simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem rowRangeMatrix_covers (W : RowEntry D R T) (K : Fin D.mesh.count)
    (x : CellVars D R K → ℂ) (hx : InRowRange W K x) :
    letI := T.slavedFintype
    ∃ a : RangeColumn T K → ℝ, x = rowRangeMatrix W K *ᵥ (fun j => (a j : ℂ)) := by
  classical
  let _ : Fintype T.Slaved := T.slavedFintype
  obtain ⟨y, β, γ, hrow, hκ, hζ⟩ := hx
  refine ⟨rowRangeArgs K x y β γ, ?_⟩
  funext v
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  by_cases h : isRow W K v
  · rcases v with (d | i) | i
    · have hv := hrow d h
      rw [hv]
      simp only [rowRangeMatrix, rowRangeMatrixWithHead, ite_eq_left h, rowRangeArgs, zero_mul, Finset.sum_const_zero, add_zero,
        sum_parts, rowVec_sum]
      have eq (f : ℤ × ℤ → ℂ) :
          (∑ ι : D.mesh.resolved K, f ι.1) = ∑ ι ∈ D.mesh.resolved K, f ι :=
        Finset.sum_attach (D.mesh.resolved K) f
      rw [eq (fun ι => γ ι * headUnit D R K ι (Sum.inl (Sum.inl d))), add_assoc]
    · exact (show False from h).elim
    · exact (show False from h).elim
  · simp only [rowRangeMatrix, rowRangeMatrixWithHead, ite_eq_right h, rowRangeArgs, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single v]
    · rcases v with (d | i) | i
      · simpa only [true_and, allowsImaginary, Bool.or_true, ite_true, mul_one] using (sum_parts 1 (x (.inl (.inl d)))).symm
      · simpa only [true_and, allowsImaginary, Bool.or_true, ite_true, mul_one] using (sum_parts 1 (x (.inl (.inr i)))).symm
      · rcases i with i | i
        · apply Complex.ext <;> simp [phase, part, allowsImaginary, hκ i]
        · apply Complex.ext <;> simp [phase, part, allowsImaginary, hζ i]
    · intro u _ huv
      simp [huv]
    · intro hv
      exact (hv (Finset.mem_univ v)).elim

/-- Reindex the canonical columns onto the residual certificate's finite axis. -/
theorem rowRange_covers (W : RowEntry D R T) (K : Fin D.mesh.count)
    (e : RangeColumn T K ≃ Fin width) (x : CellVars D R K → ℂ) (hx : InRowRange W K x) :
    ∃ a : Fin width → ℝ,
      x = (rowRangeMatrix W K).submatrix id e.symm *ᵥ (fun j => (a j : ℂ)) := by
  let _ : Fintype T.Slaved := T.slavedFintype
  obtain ⟨a, ha⟩ := rowRangeMatrix_covers W K x hx
  refine ⟨a ∘ e.symm, ?_⟩
  rw [ha]
  funext v
  unfold mulVec dotProduct
  change (∑ j : RangeColumn T K, rowRangeMatrix W K v j * (a j : ℂ)) =
    ∑ j : Fin width, rowRangeMatrix W K v (e.symm j) * (a (e.symm j) : ℂ)
  exact (e.symm.sum_comp _).symm

end
end AlpogeBuckmaster.Translation.AssemblyElimination
