import Translation.JetSplineData

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
noncomputable section

/-- Real and imaginary parts in the actual DSL step read consecutive entries
of the same witness. The statement also applies inside a larger tensor map. -/
theorem coefficients_eval (t x : Axis) (w : Slot Γ (Data t x)) (env : Tuple Tensor Γ)
    (i : Fin t.width) (j : Fin x.width) :
    let k := t.cells+1+(x.cells+1)+2*(i.val*x.width+j.val)
    (coefficients t x w).eval env (pairCoord i j) =
      (⟨vectorEntry (env.get w) k, vectorEntry (env.get w) (k+1)⟩ : ℂ) := by
  intro k
  let addr : ℤ := ((t.cells+1+(x.cells+1) : ℕ) : ℤ) + 2*(i.val*(x.width : ℤ)+j.val)
  let part (u : Coord (Data t x).shape) (a : ℤ) :=
    ((if ((u 0).val : ℤ) - a = 0 then 1 else 0 : ℤ) : ℝ) * env.get w u
  change (∑ u : Coord (Data t x).shape, (⟨part u addr, part u (addr+1)⟩ : ℂ)) = _
  have lo : addr = (k : ℤ) := by simp [addr, k]
  have hi : addr+1 = ((k+1 : ℕ) : ℤ) := by rw [lo]; simp
  apply Complex.ext
  · simp only [Complex.re_sum, lo]
    exact sum_delta_vector (env.get w) k
  · simp only [Complex.im_sum, hi]
    exact sum_delta_vector (env.get w) (k+1)

/-- The row and column used by the raw jet decoder and the contraction
are the same for every supported pair of degrees of freedom. -/
theorem decode_coef_eq_table (w : Tensor (Data t x)) (p q : JetDof)
    (i : Fin t.width) (j : Fin x.width) (hp : t.index p = some i.val)
    (hq : x.index q = some j.val) :
    (decode t x w).coef p q =
      (coefficients t x (.here : Slot [Data t x] _)).eval (.cons w .nil) (pairCoord i j) := by
  rw [coefficients_eval]
  simp [decode, hp, hq, Tuple.get, Nat.mul_assoc]

private theorem index_lt (a : Axis) (p : JetDof) (h : a.index p = some k) : k < a.width := by
  cases p with
  | node i r =>
    simp only [Axis.index] at h
    split at h
    · rename_i valid
      obtain rfl := Option.some.inj h
      calc
        i*a.depth+r < i*a.depth+a.depth := Nat.add_lt_add_left valid.2 _
        _ = (i+1)*a.depth := (Nat.succ_mul _ _).symm
        _ ≤ a.nodes := Nat.mul_le_mul_right _ (Nat.succ_le_succ valid.1)
        _ ≤ a.width := Nat.le_add_right _ _
    · contradiction
  | bubble i r =>
    simp only [Axis.index] at h
    split at h
    · rename_i valid
      obtain rfl := Option.some.inj h
      calc
        a.nodes+i*a.bubbles+r < a.nodes+(i*a.bubbles+a.bubbles) := by
          rw [← Nat.add_assoc]; exact Nat.add_lt_add_left valid.2 _
        _ = a.nodes+(i+1)*a.bubbles := by rw [Nat.succ_mul]
        _ ≤ a.width := Nat.add_le_add_left (Nat.mul_le_mul_right _ valid.1) _
    · contradiction

/-- The first output of the endpoint test reads precisely the coefficient
of the value (derivative order zero) at the initial time knot. -/
theorem start_margin (t x : Axis) (w : Tensor (Data t x)) (ε : ℝ) (q : JetDof)
    (j : Fin x.width) (hq : x.index q = some j.val) :
    ((startAndReality t x).eval (.cons w (.cons (fun _ => ε) .nil))).get .here (vecCoord j) =
      ε - ‖(decode t x w).coef (.node 0 0) q‖ := by
  have ht : t.index (.node 0 0) = some 0 := by simp [Axis.index, Axis.depth]
  let i : Fin t.width := ⟨0, index_lt t _ ht⟩
  let c := (coefficients t x (.here : Slot [Data t x] _)).eval (.cons w .nil)
  rw [decode_coef_eq_table w _ _ i j ht hq]
  let residual (u : Coord [t.width,x.width]) :=
    ε - Real.sqrt ((c u).re^2+(c u).im^2)
  let gate (a b : ℕ) : ℝ := ((if (a : ℤ) - b = 0 then 1 else 0 : ℤ) : ℝ)
  change (∑ u : Coord [t.width,x.width], ∑ _ : Coord [],
    gate (u 0).val i.val * residual u * gate j.val (u 1).val) = ε - ‖c (pairCoord i j)‖
  have select := sum_delta_matrix residual i j
  simpa [Coord, gate, residual, Complex.norm_def, Complex.normSq_apply, pow_two] using select

/-- Every height degree of freedom, including those outside the stored support,
satisfies the paper's start condition if the finite row passes at all slacks. -/
theorem vanishesAtStart_of_checks (t x : Axis) (w : Tensor (Data t x))
    (h : ∀ ε : ℝ, 0 < ε → ∀ u,
      0 < ((startAndReality t x).eval (.cons w (.cons (fun _ => ε) .nil))).get .here u) :
    (decode t x w).VanishesAtStart := by
  intro q
  cases hq : x.index q with
  | none => exact decode_unsupported w _ _ (Or.inr hq)
  | some k =>
    let j : Fin x.width := ⟨k, index_lt x q hq⟩
    by_contra hz
    have pass := h _ (norm_pos_iff.mpr hz) (vecCoord j)
    rw [start_margin t x w _ q j hq, sub_self] at pass
    exact (lt_irrefl _ pass)

/-- The second row of `startAndReality` tests the imaginary part of each
decoded coefficient. -/
private theorem reality_margin (t x : Axis) (w : Tensor (Data t x)) (ε : ℝ)
    (i : Fin t.width) (j : Fin x.width) :
    ((startAndReality t x).eval (.cons w (.cons (fun _ => ε) .nil))).get (.next .here)
      (pairCoord i j) =
    ε - |((coefficients t x (.here : Slot [Data t x] _)).eval (.cons w .nil) (pairCoord i j)).im| := by
  let c := (coefficients t x (.here : Slot [Data t x] _)).eval (.cons w .nil)
  let gate (a b : ℕ) : ℝ := ((if (a : ℤ) - b = 0 then 1 else 0 : ℤ) : ℝ)
  have eq {n} (a b : Fin n) : gate a.val b.val = if a=b then 1 else 0 := by
    by_cases h : a=b <;> simp [gate, sub_eq_zero, h, Fin.ext_iff.symm]
  change (∑ u : Coord [t.width,x.width], ∑ _ : Coord [],
    (ε-Real.sqrt ((c u).im^2))*gate i.val (u 0).val*gate j.val (u 1).val) = _
  rw [sumMatrix]
  change (∑ a : Fin t.width, ∑ b : Fin x.width, ∑ _ : Coord [],
    (ε-Real.sqrt ((c (pairCoord a b)).im^2))*gate i.val a.val*gate j.val b.val) = _
  simp [Coord, eq, mul_ite, Real.sqrt_sq_eq_abs, Finset.sum_ite_irrel, c]

theorem hasRealCoef_of_checks (t x : Axis) (w : Tensor (Data t x))
    (h : ∀ ε : ℝ, 0 < ε → ∀ u,
      0 < ((startAndReality t x).eval (.cons w (.cons (fun _ => ε) .nil))).get (.next .here) u) :
    (decode t x w).HasRealCoef := by
  intro p q
  cases hp : t.index p with
  | none => rw [decode_unsupported w p q (Or.inl hp), map_zero]
  | some m =>
    cases hq : x.index q with
    | none => rw [decode_unsupported w p q (Or.inr hq), map_zero]
    | some n =>
      let i : Fin t.width := ⟨m, index_lt t p hp⟩
      let j : Fin x.width := ⟨n, index_lt x q hq⟩
      let z := (decode t x w).coef p q
      have hz : z.im = 0 := by
        by_contra hn
        have pass := h |z.im| (abs_pos.mpr hn) (pairCoord i j)
        rw [reality_margin, ← decode_coef_eq_table w p q i j hp hq] at pass
        exact lt_irrefl _ (show (0 : ℝ) < 0 by simpa [z] using pass)
      apply Complex.ext
      · rfl
      · change -z.im = z.im
        rw [hz, neg_zero]

/-- The paper's polynomial on a specified cell evaluated at a real point.
Each factor is an ordinary univariate polynomial at its physical coordinate. -/
theorem decoded_piece_eval (t x : Axis) (w : Tensor (Data t x)) (i j : ℕ) (r z : ℝ) :
    let H := decode t x w
    MvPolynomial.eval ![(r : ℂ), (z : ℂ)] (H.toSpline.piece i j) =
      ∑ p ∈ H.tAxis.dofs, ∑ q ∈ H.xAxis.dofs,
        H.coef p q * (H.tAxis.dofPoly i p).eval (r : ℂ) *
          (H.xAxis.dofPoly j q).eval (z : ℂ) := by
  intro H
  simp only [Breakdown.CertCell.GivenShape.JetSpline.toSpline, map_sum, map_mul,
    MvPolynomial.eval_C, embedFirst, embedSecond, eval_axis_polynomial] <;> rfl

/-- The same finite sum on the exact cell selected by the authors at every
point, including their convention at internal knots. -/
theorem decoded_evalHalf (t x : Axis) (w : Tensor (Data t x)) (r z : ℝ) :
    let H := decode t x w
    let i := Breakdown.CellCert.GivenFields.cellIndex H.tAxis.breaks r
    let j := Breakdown.CellCert.GivenFields.cellIndex H.xAxis.breaks z
    H.toSpline.evalHalf r z =
      ∑ p ∈ H.tAxis.dofs, ∑ q ∈ H.xAxis.dofs,
        H.coef p q * (H.tAxis.dofPoly i p).eval (r : ℂ) *
          (H.xAxis.dofPoly j q).eval (z : ℂ) :=
  decoded_piece_eval t x w _ _ r z

end
end AlpogeBuckmaster.Translation.JetSpline
