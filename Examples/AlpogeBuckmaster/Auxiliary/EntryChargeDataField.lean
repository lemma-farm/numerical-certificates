import Certificate.EntryChargeDataField
import Auxiliary.TreePivot
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.EntryChargeData
open NumericalCertificates SignedTree
noncomputable section

private def blend (s a b : ℝ) : ℝ := (1-s)*a + s*b

def fieldValue (a : Tensor (CornerTable classes)) (row : Fin classes) (col : Fin 7)
    (loR hiR loZ hiZ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let s := (p.1-loR)/(hiR-loR)
  let t := (p.2-loZ)/(hiZ-loZ)
  let c (k : Fin 4) := a (formCoord row col k)
  blend s (blend t (c 0) (c 1)) (blend t (c 2) (c 3))

def fieldArgs (a : Tensor (CornerTable classes)) (loR hiR loZ hiZ : ℝ) (p : ℝ × ℝ) :
    Tuple Tensor [CornerTable classes, R0, R0, R0, R0, R0, R0] :=
  .cons a (.cons (fun _ => loR) (.cons (fun _ => hiR) (.cons (fun _ => loZ) (.cons (fun _ => hiZ)
    (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil))))))

private def cornerWeight (k : Fin 4) (s t : ℝ) : ℝ :=
  RealNode.gate k 0 * (1-s) * (1-t) + RealNode.gate k 1 * (1-s) * t +
    RealNode.gate k 2 * s * (1-t) + RealNode.gate k 3 * s * t

private theorem sumScalar (v : ℝ) : (∑ _ : Coord [], v) = v := by simp [Coord]

theorem fieldMap_eval (a : Tensor (CornerTable classes)) (row : Fin classes) (col : Fin 7)
    (loR hiR loZ hiZ : ℝ) (p : ℝ × ℝ) (o : Coord []) :
    ((fieldMap classes row col).eval (fieldArgs a loR hiR loZ hiZ p)).get .here o =
      fieldValue a row col loR hiR loZ hiZ p := by
  let s := (p.1-loR)/(hiR-loR)
  let t := (p.2-loZ)/(hiZ-loZ)
  let s₀ := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], s
  let t₀ := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], t
  change (∑ u : Coord [classes,7,4], ∑ _ : Coord [], ∑ _ : Coord [],
    RealNode.gate (u 0) row * RealNode.gate (u 1) col * cornerWeight (u 2) s₀ t₀ * a u) = _
  simp only [s₀, t₀, sumScalar]
  rw [sumForms]
  change (∑ i : Fin classes, ∑ j : Fin 7, ∑ k : Fin 4, RealNode.gate i row * RealNode.gate j col *
    cornerWeight k s t * a (formCoord i j k)) = _
  calc
    _ = ∑ k : Fin 4, cornerWeight k s t * a (formCoord row col k) := by
      simp [RealNode.gate_eq, ite_mul, Finset.sum_ite_irrel]
    _ = _ := by
      rw [Fin.sum_univ_four]
      simp [cornerWeight, RealNode.gate_eq, fieldValue, blend, s, t]
      ring

theorem fieldValue_continuous (a : Tensor (CornerTable classes)) (row : Fin classes) (col : Fin 7)
    (loR hiR loZ hiZ : ℝ) : Continuous (fieldValue a row col loR hiR loZ hiZ) := by
  unfold fieldValue blend
  fun_prop

private theorem normalized_bounds {lo hi x : ℝ} (h : lo < hi) (hx : x ∈ Set.Icc lo hi) :
    (x-lo)/(hi-lo) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hx.2 lo)⟩

private theorem blend_bounds {s a b lower upper : ℝ} (h : s ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc lower upper) (hb : b ∈ Set.Icc lower upper) :
    blend s a b ∈ Set.Icc lower upper := by
  have hs : 0 ≤ 1-s := sub_nonneg.mpr h.2
  constructor
  · calc
      lower = (1-s)*lower + s*lower := by ring
      _ ≤ blend s a b := add_le_add (mul_le_mul_of_nonneg_left ha.1 hs) (mul_le_mul_of_nonneg_left hb.1 h.1)
  · calc
      blend s a b ≤ (1-s)*upper + s*upper :=
        add_le_add (mul_le_mul_of_nonneg_left ha.2 hs) (mul_le_mul_of_nonneg_left hb.2 h.1)
      _ = upper := by ring

/-- Bilinear interpolation preserves every common lower and upper bound on the corners. -/
theorem fieldValue_bounds (a : Tensor (CornerTable classes)) (row : Fin classes) (col : Fin 7)
    {loR hiR loZ hiZ lower upper : ℝ} {p : ℝ × ℝ}
    (hloR : loR < hiR) (hloZ : loZ < hiZ) (inside : p ∈ Set.Icc loR hiR ×ˢ Set.Icc loZ hiZ)
    (corners : ∀ k : Fin 4, a (formCoord row col k) ∈ Set.Icc lower upper) :
    fieldValue a row col loR hiR loZ hiZ p ∈ Set.Icc lower upper := by
  have s := normalized_bounds hloR inside.1
  have t := normalized_bounds hloZ inside.2
  exact blend_bounds s (blend_bounds t (corners 0) (corners 1)) (blend_bounds t (corners 2) (corners 3))

end
end AlpogeBuckmaster.Translation.EntryChargeData
