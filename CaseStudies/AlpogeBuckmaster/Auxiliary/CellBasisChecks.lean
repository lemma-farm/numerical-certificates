import Certificate.CellBasis
import Translation.EnergyLeafLowSlots
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.CellBasis
open NumericalCertificates RealNode EnergyLeaf ComplexNode.CoordinateEvaluation
open private sum_cons from Auxiliary.EnergyLeafLowSlots
noncomputable section

def samples (lo hi ε : ℝ) : Tuple Tensor [R0,R0,R0] :=
  .cons (fun _ => lo) (.cons (fun _ => hi) (.cons (fun _ => ε) .nil))

private theorem sum_axis (f : Coord [n,n,1] → ℝ) :
    (∑ u, f u) = ∑ i : Fin n, ∑ j : Fin n, f (axisCoord i j 0) := by
  rw [sum_cons]
  apply Finset.sum_congr rfl
  intro i _
  rw [sumMatrix]
  apply Finset.sum_congr rfl
  intro j _
  exact Fin.sum_univ_one _

private theorem gramMargin_eval (g : Tensor ⟨.real,[q+1,q+1,1]⟩) (ε : ℝ)
    (i j : Fin (q+1)) :
    ((gramMargin q).eval (.cons g (.cons (fun _ => ε) .nil))).get .here (pairCoord i j) =
      ε - |g (axisCoord i j 0) - (if i = j then 1 else 0)| := by
  change (∑ u : Coord [q+1,q+1,1], ∑ _ : Coord [],
    (ε - Real.sqrt ((g u - (gate i j : ℝ))^2)) *
      (gate i (u 0) : ℝ) * (gate j (u 1) : ℝ)) = _
  simp_rw [sum_scalar]
  rw [sum_axis]
  change (∑ a : Fin (q+1), ∑ b : Fin (q+1),
    (ε-Real.sqrt ((g (axisCoord a b 0) - (gate i j : ℝ))^2)) *
      (gate i a : ℝ) * (gate j b : ℝ)) = _
  simp [gate_cast, mul_ite, Real.sqrt_sq_eq_abs]

theorem gram_eval (shift : ℕ) (c : Tensor (BasisCoefficients q)) (lo hi ε : ℝ)
    (i j : Fin (q+1)) :
    (((moments q shift).pipeMaps (gramMargin q)).eval (.cons c (samples lo hi ε))).get .here (pairCoord i j) =
      ε - |axisPairing c lo hi shift i j (0 : Fin 1) - (if i=j then 1 else 0)| := by
  let env := Tuple.cons c (samples lo hi ε)
  let g := (axisSlotPairing q 0 shift (.here : Slot (Args q) _) (.next .here) (.next (.next .here))).eval env
  rw [TensorMap.pipeMaps_eval]
  change ((gramMargin q).eval (.cons g (.cons (fun _ => ε) .nil))).get .here (pairCoord i j) = _
  rw [gramMargin_eval]
  have atPoint : g (axisCoord i j 0) = axisPairing c lo hi shift i j (0 : Fin 1) :=
    axisSlotPairing_eval env _ _ _ shift i j _
  rw [atPoint]

private theorem read_entry (c : Tensor (BasisCoefficients q)) (i j : Fin (q+1)) :
    (∑ u : Coord [q+1,q+1], c u * (gate i (u 0) : ℝ) * (gate j (u 1) : ℝ)) = c (pairCoord i j) := by
  rw [sumMatrix]
  change (∑ a : Fin (q+1), ∑ b : Fin (q+1),
    c (pairCoord a b) * (gate i a : ℝ) * (gate j b : ℝ)) = _
  simp_rw [sum_gate]

theorem triangle_eval (i j : Fin (q+1)) (c : Tensor (BasisCoefficients q)) (lo hi ε : ℝ)
    (o : Coord []) :
    ((triangle i j).eval (.cons c (samples lo hi ε))).get .here o =
      if i = j then c (pairCoord i j) else ε - |c (pairCoord i j)| := by
  let v := ∑ u : Coord [q+1,q+1], c u * (gate i (u 0) : ℝ) * (gate j (u 1) : ℝ)
  have hv : v = c (pairCoord i j) := read_entry c i j
  by_cases hij : i = j
  · subst j
    change (∑ _ : Coord [], ∑ _ : Coord [], Expr.eval _ (if i = i then _ else _)) = _
    simp only [ite_true]
    change (∑ _ : Coord [], ∑ _ : Coord [], v) = _
    simp [Coord, hv]
  · simp only [triangle, ite_eq_right hij]
    change (∑ _ : Coord [], ∑ _ : Coord [], (ε - Real.sqrt (v^2))) = _
    simp [Coord, hv, Real.sqrt_sq_eq_abs]

structure Checked (c : Tensor (BasisCoefficients q)) (shift : ℕ) (lo hi : ℝ) : Prop where
  pass : ∀ r ∈ checks q shift, ∀ ε, 0 < ε → r.Mem c (samples lo hi ε)

private theorem exact_of_slack {x y : ℝ} (h : ∀ ε, 0 < ε → 0 < ε - |x-y|) : x = y := by
  by_contra ne
  have hp := h |x-y| (abs_pos.mpr (sub_ne_zero.mpr ne))
  linarith

theorem Checked.gram {c : Tensor (BasisCoefficients q)} {lo hi : ℝ} {shift : ℕ}
    (h : Checked c shift lo hi) (i j : Fin (q+1)) :
    axisPairing c lo hi shift i j (0 : Fin 1) = (if i=j then 1 else 0) := by
  apply exact_of_slack
  intro ε he
  let g : Region (BasisCoefficients q) [R0,R0,R0] :=
    ⟨[[q+1,q+1]],(moments q shift).pipeMaps (gramMargin q)⟩
  have pass := h.pass g (List.mem_cons_self) ε he
  exact (gram_eval shift c lo hi ε i j) ▸ pass.1 (pairCoord i j)

private theorem Checked.triangle {c : Tensor (BasisCoefficients q)} {lo hi : ℝ} {shift : ℕ}
    (h : Checked c shift lo hi) (i j : Fin (q+1)) (le : i ≤ j) (ε : ℝ) (he : 0 < ε) :
    0 < (if i=j then c (pairCoord i j) else ε - |c (pairCoord i j)|) := by
  let r : Region (BasisCoefficients q) [R0,R0,R0] := ⟨[[]],CellBasis.triangle i j⟩
  have hr : r ∈ checks q shift := List.mem_cons_of_mem _ <| List.mem_flatMap.mpr
    ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true le⟩,rfl⟩⟩
  have pass := h.pass r hr ε he
  let o : Coord [] := fun a => Fin.elim0 a
  exact (triangle_eval i j c lo hi ε o) ▸ pass.1 o

theorem Checked.diagonal {c : Tensor (BasisCoefficients q)} {lo hi : ℝ} {shift : ℕ}
    (h : Checked c shift lo hi) (i : Fin (q+1)) : 0 < c (pairCoord i i) := by
  simpa using h.triangle i i le_rfl 1 zero_lt_one

theorem Checked.upper {c : Tensor (BasisCoefficients q)} {lo hi : ℝ} {shift : ℕ}
    (h : Checked c shift lo hi) (i j : Fin (q+1)) (lt : i < j) : c (pairCoord i j) = 0 := by
  apply exact_of_slack
  intro ε he
  simpa only [sub_zero, ite_eq_right lt.ne] using h.triangle i j lt.le ε he

end
end AlpogeBuckmaster.Translation.CellBasis
