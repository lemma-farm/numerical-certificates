import Certificate.CellParam
import Auxiliary.ModeCover

namespace AlpogeBuckmaster.Translation.CellParam

open NumericalCertificates RealNode
open ComplexNode (CMat)
open Breakdown.CellCert.CellFormula
open scoped Matrix.Norms.Operator NNReal

noncomputable section

/-- The matrix uses the paper's actual relation row for every selected index. -/
def Selection.decode (s : Selection L rows) : ParamData L.Datum where
  relCount := rows
  relation i := L.relationRow (s.selection i)
  solved := s.solved
  skeleton := s.skeleton

def readMatrix (data : Tensor (CMat n n)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => data (pairCoord i j)

def Selection.blockTensor (s : Selection L rows) : Tensor (CMat rows rows) :=
  fun o => s.decode.solvedBlock (o 0) (o 1)

def inverseArgs (s : Selection L rows) (inv : Tensor (CMat rows rows)) :
    Tuple Tensor [CMat rows rows,CMat rows rows] :=
  .cons s.blockTensor (.cons inv .nil)

private def gate (i j : Fin n) : ℝ :=
  ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · simp [gate,h]
  · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp [gate,sub_eq_zero,h,hv]

private def product (A B : Tensor (CMat n n)) (o : Coord [n,n]) : ℂ :=
  ∑ a : Coord [n,n], ∑ b : Coord [n,n],
    A a * B b * (gate (o 0) (a 0) : ℂ) * (gate (a 1) (b 0) : ℂ) * (gate (o 1) (b 1) : ℂ)

private theorem product_eval (A B : Tensor (CMat n n)) (i j : Fin n) :
    product A B (pairCoord i j) = (readMatrix A * readMatrix B) i j := by
  unfold product
  simp_rw [sumMatrix]
  change (∑ a : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ b : Fin n,
    A (pairCoord a k) * B (pairCoord l b) * (gate i a : ℂ) * (gate k l : ℂ) * (gate j b : ℂ)) = _
  simp [gate_eq, apply_ite, Finset.sum_ite_irrel, Matrix.mul_apply, readMatrix]

private theorem norm_formula (z : ℂ) :
    Real.sqrt (z.re^2+z.im^2) = ‖z‖ := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [pow_two]

private def rowError (A B : Tensor (CMat n n)) (i : Fin n) : ℝ :=
  ∑ o : Coord [n,n],
    ‖(gate i (o 1) : ℂ) - product A B o‖ * gate i (o 0)

private theorem rowError_eval (A B : Tensor (CMat n n)) (i : Fin n) :
    rowError A B i = ∑ j, ‖(1 - readMatrix A * readMatrix B) i j‖ := by
  unfold rowError
  rw [sumMatrix]
  change (∑ a : Fin n, ∑ j : Fin n, ‖(gate i j : ℂ) - product A B (pairCoord a j)‖ * gate i a) = _
  simp [gate_eq, apply_ite, Finset.sum_ite_irrel, product_eval, Matrix.one_apply]

private theorem inverseCheck_row (valid : Bool) (A B : Tensor (CMat n n)) (i : Fin n) :
    ((inverseCheck n valid).eval (.cons A (.cons B .nil))).get (.next .here) (vecCoord i) =
      1 - ∑ j, ‖(1 - readMatrix A * readMatrix B) i j‖ := by
  let δ (v : Coord [n,n]) (u : Fin n) : ℂ := (gate u (v 1) : ℂ) - product A B v
  change (∑ o : Coord [n],
    (1 - ∑ v : Coord [n,n], Real.sqrt ((δ v (o 0)).re^2 + (δ v (o 0)).im^2) *
      gate (o 0) (v 0)) * gate i (o 0)) = _
  simp_rw [norm_formula]
  rw [sumVector]
  change (∑ a : Fin n, (1-rowError A B a) * gate i a) = _
  simp [gate_eq, mul_ite, rowError_eval]

private theorem inverseCheck_layout (valid : Bool) (A B : Tensor (CMat n n)) (u : Coord []) :
    ((inverseCheck n valid).eval (.cons A (.cons B .nil))).get .here u =
      if valid then 1 else 0 := by
  cases valid <;> rfl

/-- A strict row norm of the inverse residual forces a trivial kernel for
the matrix product and hence makes the selected block invertible. -/
private theorem det_unit_of_rows (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i, (∑ j, ‖(1 - A*B) i j‖) < 1) : IsUnit A.det := by
  let E := 1 - A * B
  have hn : ‖E‖ < 1 := by
    rw [Matrix.linfty_opNorm_def]
    change ((Finset.univ : Finset (Fin n)).sup (fun i => ∑ j, ‖E i j‖₊)) < (1 : ℝ≥0)
    refine (Finset.sup_lt_iff (show (⊥ : ℝ≥0) < 1 from zero_lt_one)).2 ?_
    intro i _
    change ((∑ j, ‖E i j‖₊ : ℝ≥0) : ℝ) < 1
    simpa only [NNReal.coe_sum, coe_nnNorm] using h i
  have hd : (A * B).det ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hEx : E.mulVec x = x := by simp [E, Matrix.sub_mulVec, hzero]
    have hle := Matrix.linfty_opNorm_mulVec E x
    rw [hEx] at hle
    have hlt : ‖E‖ * ‖x‖ < ‖x‖ := by
      simpa using mul_lt_mul_of_pos_right hn (norm_pos_iff.mpr hx)
    exact (not_le_of_gt hlt) hle
  rw [Matrix.det_mul] at hd
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hd)

theorem Selection.isCellParam_of_checks (s : Selection L rows) (inv : Tensor (CMat rows rows))
    (pass : allPositive [[],[rows]]
      ((inverseCheck rows (decide s.Valid)).eval (inverseArgs s inv))) :
    IsCellParam L s.decode s.selection := by
  let probe : Coord [] := fun j => Fin.elim0 j
  have hvalid : 0 < (if decide s.Valid then 1 else 0 : ℝ) := by
    rw [← inverseCheck_layout (decide s.Valid) s.blockTensor inv probe]
    exact pass.1 probe
  have valid : s.Valid := by
    by_contra h
    simp [h] at hvalid
  have hinvert : IsUnit (readMatrix s.blockTensor).det := by
    apply det_unit_of_rows _ (readMatrix inv)
    intro i
    apply sub_pos.mp
    rw [← inverseCheck_row (decide s.Valid) s.blockTensor inv i]
    exact pass.2.1 (vecCoord i)
  exact ⟨⟨s.solved.injective,valid.1,hinvert⟩,fun _ => rfl,valid.2⟩

private theorem pair_eta (x : Tuple Tensor [A,B]) :
    .cons (x.get .here) (.cons (x.get (.next .here)) .nil) = x := by
  cases x with
  | cons a rest =>
    cases rest with
    | cons b tail => cases tail; rfl

theorem Selection.isCellParam_of_witness (s : Selection L rows)
    (values : TensorMap [W] [CMat rows rows,CMat rows rows])
    (w : (certificate rows (decide s.Valid) values).witness)
    (block_eq : (values.eval (.cons w.val .nil)).get .here = s.blockTensor) :
    IsCellParam L s.decode s.selection := by
  let args := values.eval (.cons w.val .nil)
  have checked := ModeCover.checked_positive (shapes := [[],[rows]])
    ⟨[],.ret .nil⟩ values (inverseCheck rows (decide s.Valid)) w .nil trivial
  apply s.isCellParam_of_checks (args.get (.next .here))
  have eq : inverseArgs s (args.get (.next .here)) = args := by
    unfold inverseArgs
    rw [← block_eq]
    exact pair_eta args
  rw [eq]
  exact checked

/-- Replay on the same packed witness as the rest of the layout. The replay
must project the actual selected block, along with the candidate inverse. -/
theorem Selection.isCellParam_of_replay (s : Selection L rows) (w : Tensor W)
    (inv : Tensor (CMat rows rows))
    (pass : ModeCover.Replay w (shapes := [[],[rows]]) (inverseCheck rows (decide s.Valid))
      (fun _ : Unit => inverseArgs s inv)) :
    IsCellParam L s.decode s.selection :=
  s.isCellParam_of_checks inv (pass.positive ())

end
end AlpogeBuckmaster.Translation.CellParam
