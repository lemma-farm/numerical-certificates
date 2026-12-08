import Translation.JetCellSelection
import Translation.JoinedScalar

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode Splines PlaneJoins
open Breakdown.CellCert.GivenFields (Spline cellIndex)
noncomputable section

def blend (v : Tensor (Vec (n+1))) (i : Fin n) (u : ℝ) : ℝ :=
  (1-u) * v (vecCoord i.castSucc) + u * v (vecCoord i.succ)

private theorem blend_sum (v : Tensor (Vec (n+1))) (i : Fin n) (a : ℝ) :
    (∑ b : Coord [n+1], ∑ _ : Coord [],
      ((1-a) * gate (k := .real) i.val (b 0).val + a * gate (k := .real) (i.val+1) (b 0).val) * v b)
      = blend v i a := by
  simp only [show ∀ r : ℝ, (∑ _ : Coord [], r) = r from fun r => by simp [Coord],
    sumVector]
  change (∑ j : Fin (n+1),
    ((1-a) * gate (k := .real) i.castSucc.val j.val +
      a * gate (k := .real) i.succ.val j.val) * v (vecCoord j)) = _
  have select (k : Fin (n+1)) :
      (∑ j : Fin (n+1), gate (k := .real) k.val j.val * v (vecCoord j)) = v (vecCoord k) := by
    simp [gate_real_fin, ite_mul]
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, blend]
  rw [select i.castSucc,select i.succ]

private theorem pick (i : Fin n) (f : Fin n → ℂ) :
    (∑ j, f j * gate (k := .complex) i.val j.val) = f i := by
  rw [Finset.sum_eq_single i]
  · simp [gate_complex]
  · intro j _ h
    have ne : i.val ≠ j.val := fun eq => h (Fin.ext eq.symm)
    simp [gate_complex, ne]
  · simp

theorem evalCells_eval (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (u v : ℝ) :
    ((evalCells nt nx dt dx).eval (.cons c (.cons t (.cons x
      (.cons (fun _ => u) (.cons (fun _ => v) .nil)))))).get .here (pairCoord i j) =
      MvPolynomial.eval ![(blend t i u : ℂ),(blend x j v : ℂ)] ((decodeHalf t x c).piece i.val j.val) := by
  let tc (a : Fin nt) := ∑ b : Coord [nt+1], ∑ _ : Coord [],
    ((1-u) * gate (k := .real) a.val (b 0).val + u * gate (k := .real) (a.val+1) (b 0).val) * t b
  let xc (a : Fin nx) := ∑ b : Coord [nx+1], ∑ _ : Coord [],
    ((1-v) * gate (k := .real) a.val (b 0).val + v * gate (k := .real) (a.val+1) (b 0).val) * x b
  have ht (a : Fin nt) : tc a = blend t a u := blend_sum t a u
  have hx (a : Fin nx) : xc a = blend x a v := blend_sum x a v
  change (∑ b : Coord [nt,nx,dt+1,dx+1], ∑ r : Coord [nt], ∑ z : Coord [nx],
    c b * ((tc (r 0) ^ (b 2).val * xc (z 0) ^ (b 3).val : ℝ) : ℂ) *
      gate (k := .complex) i.val (b 0).val * gate (k := .complex) j.val (b 1).val *
      gate (k := .complex) i.val (r 0).val * gate (k := .complex) j.val (z 0).val) = _
  simp only [sum_coeffs, sumVector]
  change (∑ a : Fin nt, ∑ b : Fin nx, ∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
    ∑ r : Fin nt, ∑ z : Fin nx,
    c (coeffCoord a b p q) * ((tc r ^ p.val * xc z ^ q.val : ℝ) : ℂ) *
      gate (k := .complex) i.val a.val * gate (k := .complex) j.val b.val *
      gate (k := .complex) i.val r.val * gate (k := .complex) j.val z.val) = _
  simp only [ht,hx,pick]
  let eval (a : Fin nt) (b : Fin nx) :=
    ∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
      c (coeffCoord a b p q) * ((blend t i u ^ p.val * blend x j v ^ q.val : ℝ) : ℂ)
  have factor (a : Fin nt) (b : Fin nx) :
      (∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
        c (coeffCoord a b p q) * ((blend t i u ^ p.val * blend x j v ^ q.val : ℝ) : ℂ) *
          gate (k := .complex) i.val a.val * gate (k := .complex) j.val b.val) =
      eval a b * gate (k := .complex) i.val a.val * gate (k := .complex) j.val b.val := by
    simp only [eval,Finset.sum_mul]
  simp only [factor,pick]
  change eval i j = _
  unfold eval
  simp only [decodeHalf, i.isLt, j.isLt, dite_true, map_sum, map_mul, MvPolynomial.eval_C, map_pow,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private theorem axis_cell (v : Tensor (Vec (n+1))) (z : ℝ)
    (sort : (List.ofFn (v ∘ vecCoord)).Pairwise (· < ·))
    (first : (List.ofFn (v ∘ vecCoord)).head? = some 0)
    (last : (List.ofFn (v ∘ vecCoord)).getLast? = some 1)
    (hz : z ∈ Set.Icc 0 1) :
    ∃ i : Fin n, cellIndex (List.ofFn (v ∘ vecCoord)) z = i.val ∧
      ∃ u ∈ Set.Icc (0:ℝ) 1, blend v i u = z := by
  let f := v ∘ vecCoord
  have hf : f 0 = 0 := by simpa only [List.ofFn_succ,List.head?_cons,Option.some.injEq] using first
  have hl : f (Fin.last n) = 1 := by
    simpa only [List.ofFn_succ_last,List.getLast?_append,List.getLast?_singleton,Option.some_or,
      Option.some.injEq] using last
  have mono : StrictMono f := List.pairwise_ofFn.mp sort
  have bracket (g : Fin (n+1) → ℝ) (lo : g 0 = 0) (hi : g (Fin.last n) = 1)
      (hm : StrictMono g) :
      ∃ i : Fin n, cellIndex (List.ofFn g) z = i.val ∧ g i.castSucc ≤ z ∧ z ≤ g i.succ := by
    cases n with
    | zero => simp_all
    | succ n => exact JetSpline.cellIndex_bracket g hm (z := z) (lo ▸ hz.1) (hi ▸ hz.2)
  obtain ⟨i,idx,uBelow,uAbove⟩ := bracket f hf hl mono
  let lo := f i.castSucc
  let hi := f i.succ
  have gap : 0 < hi-lo := sub_pos.mpr (mono Fin.castSucc_lt_succ)
  refine ⟨i,idx,(z-lo)/(hi-lo),⟨div_nonneg (sub_nonneg.mpr uBelow) gap.le,
    (div_le_one gap).mpr (sub_le_sub_right uAbove lo)⟩,?_⟩
  have term : (hi-lo) * ((z-lo)/(hi-lo)) = z-lo := by field_simp
  change (1 - (z-lo)/(hi-lo)) * lo + ((z-lo)/(hi-lo)) * hi = z
  linarith only [term]

/-- The selected paper cell is among the tested traces at every point in the
closed chart square, including the selector's choice at knots. -/
theorem exists_evalCells_evalHalf (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (mesh : Breakdown.CellCert.GivenFields.IsTensorMesh (decodeHalf t x c).mesh)
    (r z : ℝ) (hr : r ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) :
    ∃ (i : Fin nt) (j : Fin nx) (u v : ℝ), u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧
      ((evalCells nt nx dt dx).eval (.cons c (.cons t (.cons x
        (.cons (fun _ => u) (.cons (fun _ => v) .nil)))))).get .here (pairCoord i j) =
        (decodeHalf t x c).evalHalf r z := by
  obtain ⟨i,hi,u,hu,hru⟩ := axis_cell t r mesh.t_sorted mesh.t_first mesh.t_last hr
  obtain ⟨j,hj,v,hv,hzv⟩ := axis_cell x z mesh.x_sorted mesh.x_first mesh.x_last hz
  refine ⟨i,j,u,v,hu,hv,?_⟩
  rw [evalCells_eval,hru,hzv]
  unfold Spline.evalHalf
  change _ = MvPolynomial.eval _ ((decodeHalf t x c).piece
    (cellIndex (List.ofFn (t ∘ vecCoord)) r) (cellIndex (List.ofFn (x ∘ vecCoord)) z))
  rw [hi,hj]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
