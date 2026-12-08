import Certificate.AssemblyElimination
import Auxiliary.GramForm
import Auxiliary.Scalars
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open NumericalCertificates RealNode ComplexNode Matrix
open Breakdown.CellCert.CellFormula
open scoped ComplexOrder
noncomputable section

attribute [local irreducible] Region.Mem

private def gate (i j : ℕ) : ℝ := ((if (i : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_fin (i j : Fin n) : gate i.val j.val = if i = j then 1 else 0 := by
  by_cases h : i=j <;> simp [gate,h,sub_eq_zero,show i.val = j.val ↔ i=j from Fin.ext_iff.symm]

theorem weakTable_nonneg (w : (weakTable n).witness) (i : Fin n) : 0 ≤ w.val (vecCoord i) := by
  apply (nonnegative_iff_positive_slack _).2
  intro ε hε
  let args : Tuple Tensor [R0] := .cons (fun _ => ε) .nil
  have pre : (weakTable n).premise.Mem w.val args := by
    unfold Region.Mem
    exact ⟨fun _ => hε, trivial⟩
  have h := w.property args pre
  unfold Region.Mem at h
  have margin := h.1 (vecCoord i)
  change 0 < ∑ u : Coord [n], ∑ _ : Coord [], (w.val u + ε) * gate i.val (u 0).val at margin
  simpa [Fintype.sum_unique, sumVector, gate_fin, mul_ite, vecCoord] using margin

theorem positiveTable_pos (w : (positiveTable n).witness) (i : Fin n) : 0 < w.val (vecCoord i) := by
  have h := w.property .nil (by unfold Region.Mem; trivial)
  unfold Region.Mem at h
  exact h.1 (vecCoord i)

def readMatrix (a : Tensor (CMat n n)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => a (pairCoord i j)

def matrixTable {V : Type} (e : V ≃ Fin n) (a : Matrix V V ℂ) : Tensor (CMat n n) :=
  fun o => a (e.symm (o 0)) (e.symm (o 1))

private theorem addSlack_eval (a b : Tensor R0) (o : Coord []) :
    (addSlack.eval (.cons a (.cons b .nil))).get .here o = a o + b o := by
  change (∑ i : Coord [], ∑ j : Coord [], (a i + b j)) = _
  have one (i : Coord []) : i = o := funext (fun j => Fin.elim0 j)
  simp [Coord, show ∀ i, a i = a o from fun i => congrArg a (one i),
    show ∀ i, b i = b o from fun i => congrArg b (one i)]

private theorem weakForm_eval (a : Tensor (CMat n n)) (x : Fin n → ℂ) (ε : ℝ) (o : Coord []) :
    ((weakForm n).conclusion.residuals.eval
      (.cons a (.cons (fun _ => ε) (.cons (fun c => x (c 0)) .nil)))).get .here o =
      quadFormValue (readMatrix a) x + |1 - CellRows.vectorSquare x| + ε := by
  simp only [weakForm, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  let g := (CellRows.gramMargin n).eval (.cons a (.cons (fun c => x (c 0)) .nil))
  change (addSlack.eval (.cons (g.get .here) (.cons (fun _ => ε) .nil))).get .here o = _
  rw [addSlack_eval, CellRows.gramMargin_eval]
  rfl

private theorem weakForm_unit (w : (weakForm n).witness) (x : Fin n → ℂ)
    (unit : CellRows.vectorSquare x = 1) : 0 ≤ quadFormValue (readMatrix w.val) x := by
  apply (nonnegative_iff_positive_slack _).2
  intro ε hε
  let args : Tuple Tensor [R0, CVec n] := .cons (fun _ => ε) (.cons (fun c => x (c 0)) .nil)
  have pre : (weakForm n).premise.Mem w.val args := by
    unfold Region.Mem
    exact ⟨fun _ => hε, trivial⟩
  have h := w.property args pre
  unfold Region.Mem at h
  let o : Coord [] := fun k => Fin.elim0 k
  have margin := h.1 o
  change 0 < (((weakForm n).conclusion.residuals.eval (.cons w.val args)).get .here o) at margin
  simpa [args, weakForm_eval, unit] using margin

theorem weakForm_nonneg (w : (weakForm n).witness) (x : Fin n → ℂ) :
    0 ≤ quadFormValue (readMatrix w.val) x := by
  by_cases hx : x = 0
  · simp [hx, quadFormValue]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hpos : 0 < CellRows.vectorSquare x :=
    lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
      (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j)) (Finset.mem_univ i))
  let a := (Real.sqrt (CellRows.vectorSquare x))⁻¹
  have hs : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have unit : a * a * CellRows.vectorSquare x = 1 := by
    unfold a
    conv_lhs => arg 2; rw [← Real.mul_self_sqrt hpos.le]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
  let y := (a : ℂ) • x
  have hy : CellRows.vectorSquare y = 1 := by
    simpa only [CellRows.vectorSquare, y, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, ← Finset.mul_sum] using unit
  have h := weakForm_unit w y hy
  have scale : quadFormValue (readMatrix w.val) y = a * (a * quadFormValue (readMatrix w.val) x) := by
    simp [quadFormValue, y, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
  rw [scale] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hs) hs

theorem positiveForm_posDef (w : (positiveForm n).witness) (h : (readMatrix w.val).IsHermitian) :
    (readMatrix w.val).PosDef := by
  apply CellRows.posDef_of_gramMargin _ h
  intro x
  let args : Tuple Tensor [CVec n] := .cons (fun c => x (c 0)) .nil
  have check := w.property args (by unfold Region.Mem; trivial)
  unfold Region.Mem at check
  let o : Coord [] := fun k => Fin.elim0 k
  have margin := check.1 o
  change 0 < ((CellRows.gramMargin n).eval (.cons w.val args)).get .here o at margin
  rw [CellRows.gramMargin_eval] at margin
  exact margin

theorem posSemidef_of_nonneg {V : Type} [Fintype V] (A : Matrix V V ℂ) (h : A.IsHermitian)
    (hn : ∀ x, 0 ≤ quadFormValue A x) : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h
  intro x
  have im := congrArg Complex.im (h.star_dotProduct_mulVec_comm x x)
  change -(star x ⬝ᵥ A *ᵥ x).im = _ at im
  rw [Complex.le_def]
  exact ⟨hn x, by simp; linarith⟩

theorem quadFormValue_reindex {V U : Type} [Fintype V] [Fintype U] (e : V ≃ U)
    (A : Matrix V V ℂ) (x : V → ℂ) :
    quadFormValue (A.submatrix e.symm e.symm) (x ∘ e.symm) = quadFormValue A x := by
  unfold quadFormValue
  congr 1
  unfold dotProduct
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [Pi.star_apply, Function.comp_apply, Equiv.symm_apply_apply]
  unfold mulVec dotProduct
  rw [← e.sum_comp]
  simp [submatrix]

/-- Reindex a matrix over the paper's dependent cell coordinates onto the finite
axes presented to the DSL. -/
theorem matrix_nonneg {V : Type} [Fintype V] (e : V ≃ Fin n) (A : Matrix V V ℂ)
    (check : ∀ xs, (weakForm n).premise.Mem (matrixTable e A) xs →
      (weakForm n).conclusion.Mem (matrixTable e A) xs) :
    ∀ x, 0 ≤ quadFormValue A x := by
  intro x
  have h := weakForm_nonneg (⟨matrixTable e A, check⟩ : (weakForm n).witness) (x ∘ e.symm)
  rw [show readMatrix (matrixTable e A) = A.submatrix e.symm e.symm from rfl,
    quadFormValue_reindex] at h
  exact h

end
end AlpogeBuckmaster.Translation.AssemblyElimination
