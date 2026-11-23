import Certificate.InstanceDataPins
import Translation.PotentialPins

namespace AlpogeBuckmaster.Translation.InstanceDataPins

open NumericalCertificates Breakdown.CertCell PotentialEntry
open Breakdown.CellCert.CellAnalysis (CellBox)
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

attribute [local irreducible] Region.Mem

private theorem checked (s : Layout P k n) (w : (certificate s).witness) (r : Region P [R0])
    (hr : r ∈ checks s) (ε : ℝ) (hε : 0 < ε) :
    r.Mem w.val (.cons (fun _ => ε) .nil) :=
  member_mem (checks s) _ w.val _ (w.property _ ((positiveSlack_mem _ _).mpr (fun _ => hε))) r hr

private theorem labelCheck_mem (s : Layout P k n) (i : Fin k) (K : Fin n) :
    labelCheck (s i) K ∈ checks s := by
  unfold checks
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨K, List.mem_finRange K, List.mem_cons_self⟩⟩

private theorem labels_of_witness (s : Layout P k n) (w : (certificate s).witness)
    (i : Fin k) (K : Fin n) : closedLabels (s i) K := by
  have h := checked s w _ (labelCheck_mem s i K) 1 zero_lt_one
  unfold Region.Mem at h
  have pos := h.1 (fun u => Fin.elim0 u)
  by_contra hn
  simp only [hn, ite_false] at pos
  change 0 < ((0 : ℤ) : ℝ) at pos
  norm_num at pos

private theorem coefficientCheck_mem (s : Layout P k n) (i : Fin k) (K : Fin n)
    (l : CellMesh.Key) (hl : l ∈ compared (s i) K) (a b : Fin 3) :
    coefficientCheck (s i) K l a b ∈ checks s := by
  have hm : l ∈ comparedList (s i) K := (Finset.mem_sort (α := ℤ ×ₗ ℤ) (r := (· ≤ ·))).mpr hl
  unfold checks
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨K, List.mem_finRange K,
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l, hm,
        List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
          List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩⟩)⟩⟩

private def gate (i j : ℕ) : ℝ := ((if (i : ℤ) - j = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : ℕ) : gate i j = if i = j then 1 else 0 := by
  simp [gate, sub_eq_zero]

private theorem gate_complex (i j : ℕ) : (gate i j : ℂ) = if i = j then 1 else 0 := by
  rw [gate_eq]
  split <;> simp

private theorem select_fin (f : Fin n → ℂ) (j : ℕ) :
    (∑ u : Fin n, (if u.val = j then 1 else 0) * f u) =
      if h : j < n then f ⟨j,h⟩ else 0 := by
  by_cases hj : j < n
  · let v : Fin n := ⟨j,hj⟩
    have hv (u : Fin n) : u.val = j ↔ u = v := by
      change u.val = v.val ↔ _
      exact Fin.ext_iff.symm
    simp [hv, ite_mul, hj, v]
  · have ne (u : Fin n) : u.val ≠ j := fun h => hj (h ▸ u.isLt)
    simp [ne, hj]

private def coefficient (p : CellPoly) (i j : ℕ) : ℂ :=
  if hi : i < p.deg+1 then
    if hj : j < p.deg+1 then p.coef ⟨i,hi⟩ ⟨j,hj⟩ else 0
  else 0

private theorem pad_eval (d e : ℕ) (a : Tensor (Coefficients d)) (i j : Fin (e+1)) :
    read (pad d e) a (pairCoord i j) = coefficient (CellPolynomials.decodeCellPoly d a) i.val j.val := by
  change (∑ p : Coord [d+1,d+1],
    ((gate (p 0).val i.val * gate (p 1).val j.val : ℝ) : ℂ) * a p) = _
  rw [sumMatrix]
  change (∑ p : Fin (d+1), ∑ q : Fin (d+1),
    ((gate p.val i.val * gate q.val j.val : ℝ) : ℂ) * a (pairCoord p q)) = _
  simp only [Complex.ofReal_mul, gate_complex, mul_assoc, ← Finset.mul_sum, select_fin]
  rfl

private theorem singleton {t : TensorTy} (x : Tuple Tensor [t]) :
    x = .cons (x.get .here) .nil := by
  cases x with | cons a xs => cases xs; rfl

private theorem coefficientView_eval (s : PinCellLayout P n) (w : Tensor P) (K : Fin n)
    (l : CellMesh.Key) (a b : Fin 3) (d : ℕ) (i j : Fin (d+1)) :
    read (coefficientView s K l a b d) w (pairCoord i j) =
      coefficient ((decodePinCells s w).comp K l a b) i.val j.val := by
  by_cases h : l ∈ s.coefficientLabels K
  · simp only [coefficientView, decodePinCells, dite_eq_left h]
    unfold PotentialEntry.read
    rw [pipeMaps_eval, singleton (((s.polynomial K ⟨l,h⟩ a b).data).eval (.cons w .nil))]
    exact pad_eval _ _ _ i j
  · simp only [coefficientView, decodePinCells, dite_eq_right h]
    change 0 = coefficient CellPoly.zero i.val j.val
    unfold coefficient
    split
    · split <;> rfl
    · rfl

private theorem margins_eval (d : ℕ) (L R : Tensor (Coefficients d)) (ε : ℝ) (i j : Fin (d+1)) :
    ((conjugateMargins d).eval (.cons L (.cons R (.cons (fun _ => ε) .nil)))).get .here (pairCoord i j) =
      ε - ((L (pairCoord i j)).re - (R (pairCoord i j)).re)^2 -
        ((L (pairCoord i j)).im + (R (pairCoord i j)).im)^2 := by
  change (∑ u : Coord [d+1,d+1], ∑ v : Coord [d+1,d+1], ∑ _ : Coord [],
    (ε - ((L u).re - (R v).re)^2 - ((L u).im + (R v).im)^2) *
      gate i.val (u 0).val * gate j.val (u 1).val * gate i.val (v 0).val * gate j.val (v 1).val) = _
  simp_rw [sumMatrix]
  change (∑ a : Fin (d+1), ∑ b : Fin (d+1), ∑ c : Fin (d+1), ∑ e : Fin (d+1), ∑ _ : Coord [],
    (ε - ((L (pairCoord a b)).re - (R (pairCoord c e)).re)^2 -
      ((L (pairCoord a b)).im + (R (pairCoord c e)).im)^2) *
      gate i.val a.val * gate j.val b.val * gate i.val c.val * gate j.val e.val) = _
  simp [Coord, gate_eq, ← Fin.ext_iff, mul_ite, Finset.sum_ite_irrel]

private theorem coefficient_margin (s : PinCellLayout P n) (w : Tensor P) (K : Fin n)
    (l : CellMesh.Key) (a b : Fin 3) (ε : ℝ)
    (h : (coefficientCheck s K l a b).Mem w (.cons (fun _ => ε) .nil)) :
    let d := max (degreeAt s K (-l) a b) (degreeAt s K l a b)
    ∀ i j : Fin (d+1),
      let u := coefficient ((decodePinCells s w).comp K (-l) a b) i.val j.val
      let v := coefficient ((decodePinCells s w).comp K l a b) i.val j.val
      0 < ε - (u.re-v.re)^2 - (u.im+v.im)^2 := by
  intro d i j u v
  have run : ((conjugateMargins d).eval (.cons (read (coefficientView s K (-l) a b d) w)
      (.cons (read (coefficientView s K l a b d) w) (.cons (fun _ => ε) .nil)))).get .here
      (pairCoord i j) = ε - (u.re-v.re)^2 - (u.im+v.im)^2 := by
    rw [margins_eval, coefficientView_eval, coefficientView_eval]
  let input : TensorMap [P, R0] [P] := tensorMap [w, _ε] => yieldTensors [w]
  let left := input.pipeMaps (coefficientView s K (-l) a b d)
  let right := input.pipeMaps (coefficientView s K l a b d)
  let slack : TensorMap [P, R0] [R0] := .ret (.cons (.next .here) .nil)
  let both := (left.pairMaps right).pairMaps slack
  let L := (coefficientView s K (-l) a b d).eval (.cons w .nil)
  let R := (coefficientView s K l a b d).eval (.cons w .nil)
  have ev : ((both.pipeMaps (conjugateMargins d)).eval (.cons w (.cons (fun _ => ε) .nil))) =
      (conjugateMargins d).eval ((L.append R).append (.cons (fun _ => ε) .nil)) := by
    dsimp only [both,left,right]
    rw [pipeMaps_eval, pairMaps_eval, pairMaps_eval, pipeMaps_eval, pipeMaps_eval]
    rfl
  unfold Region.Mem at h
  change allPositive [[d+1,d+1]]
    ((both.pipeMaps (conjugateMargins d)).eval (.cons w (.cons (fun _ => ε) .nil))) at h
  rw [ev] at h
  rw [singleton L, singleton R] at h
  rw [← run]
  exact h.1 (pairCoord i j)

private theorem degree_eq (s : PinCellLayout P n) (w : Tensor P) (K : Fin n)
    (l : CellMesh.Key) (a b : Fin 3) :
    ((decodePinCells s w).comp K l a b).deg = degreeAt s K l a b := by
  by_cases h : l ∈ s.coefficientLabels K <;>
    simp [decodePinCells, degreeAt, h, CellPolynomials.decodeCellPoly, CellPoly.zero]

private theorem coefficients_of_witness (s : Layout P k n) (w : (certificate s).witness)
    (i : Fin k) (K : Fin n) (l : CellMesh.Key) (hl : l ∈ compared (s i) K) (a b : Fin 3) :
    let d := max (degreeAt (s i) K (-l) a b) (degreeAt (s i) K l a b)
    ∀ r z : Fin (d+1),
      coefficient ((decodePinCells (s i) w.val).comp K (-l) a b) r.val z.val =
        starRingEnd ℂ (coefficient ((decodePinCells (s i) w.val).comp K l a b) r.val z.val) := by
  intro d r z
  let u := coefficient ((decodePinCells (s i) w.val).comp K (-l) a b) r.val z.val
  let v := coefficient ((decodePinCells (s i) w.val).comp K l a b) r.val z.val
  have bounds (ε : ℝ) (hε : 0 < ε) : 0 < -(u.re-v.re)^2 - (u.im+v.im)^2 + ε := by
    have h := checked s w _ (coefficientCheck_mem s i K l hl a b) ε hε
    have m := coefficient_margin (s i) w.val K l a b ε h r z
    change 0 < ε - (u.re-v.re)^2 - (u.im+v.im)^2 at m
    linarith
  have h := (nonnegative_iff_positive_slack _).2 bounds
  have re : (u.re-v.re)^2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (u.im+v.im)]) (sq_nonneg _)
  have im : (u.im+v.im)^2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (u.re-v.re)]) (sq_nonneg _)
  change u = starRingEnd ℂ v
  apply Complex.ext
  · simpa using sub_eq_zero.mp (sq_eq_zero_iff.mp re)
  · simp only [Complex.conj_im]
    linarith [sq_eq_zero_iff.mp im]

private theorem sum_extension (f : ℕ → ℂ) {m n : ℕ} (h : m ≤ n)
    (hz : ∀ i, m ≤ i → f i = 0) :
    (∑ i : Fin m, f i.val) = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono h) (fun i _ hi => hz i ?_)
  exact Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))

private theorem eval_by_coefficients (p : CellPoly) (K : CellBox) (x : ℝ × ℝ)
    (d : ℕ) (h : p.deg ≤ d) :
    p.eval K x = ∑ i : Fin (d+1), ∑ j : Fin (d+1),
      coefficient p i.val j.val * ((K.refR x.1 : ℂ)^i.val) * ((K.refZ x.2 : ℂ)^j.val) := by
  let term (i j : ℕ) := coefficient p i j * ((K.refR x.1 : ℂ)^i) * ((K.refZ x.2 : ℂ)^j)
  change _ = ∑ i : Fin (d+1), ∑ j : Fin (d+1), term i.val j.val
  have hd : p.deg+1 ≤ d+1 := Nat.succ_le_succ h
  have hh (i j : ℕ) (hi : p.deg+1 ≤ i) : term i j = 0 := by
    simp only [term, coefficient, dite_eq_right (Nat.not_lt.mpr hi), zero_mul]
  have hk (i j : ℕ) (hj : p.deg+1 ≤ j) : term i j = 0 := by
    by_cases hi : i < p.deg+1
    · simp only [term, coefficient, dite_eq_left hi, dite_eq_right (Nat.not_lt.mpr hj), zero_mul]
    · simp only [term, coefficient, dite_eq_right hi, zero_mul]
  calc
    p.eval K x = ∑ i : Fin (p.deg+1), ∑ j : Fin (p.deg+1), term i.val j.val := by
      simp only [CellPoly.eval, term, coefficient, dite_eq_left (Fin.isLt _)]
    _ = ∑ i : Fin (d+1), ∑ j : Fin (p.deg+1), term i.val j.val :=
      sum_extension (fun i => ∑ j : Fin (p.deg+1), term i j.val) hd
        (fun i hi => by simp [hh i _ hi])
    _ = ∑ i : Fin (d+1), ∑ j : Fin (d+1), term i.val j.val :=
      Finset.sum_congr rfl (fun i _ => sum_extension (term i.val) hd (hk i.val))

/-- Sign and plane-label closure and pointwise conjugacy hold for the same pin
polynomials already decoded by the potential certificate. -/
theorem conjugateClosed_of_witness (s : Layout P k n) (w : (certificate s).witness)
    (box : Fin n → CellBox) (i : Fin k) : (decodePinCells (s i) w.val).IsConjugateClosed box := by
  refine ⟨fun K l hl => labels_of_witness s w i K l hl, ?_⟩
  intro K l a b x
  by_cases h : l ∈ compared (s i) K
  · let d := max (degreeAt (s i) K (-l) a b) (degreeAt (s i) K l a b)
    have hd₁ : ((decodePinCells (s i) w.val).comp K (-l) a b).deg ≤ d :=
      (degree_eq _ _ _ _ _ _).trans_le (le_max_left _ _)
    have hd₂ : ((decodePinCells (s i) w.val).comp K l a b).deg ≤ d :=
      (degree_eq _ _ _ _ _ _).trans_le (le_max_right _ _)
    rw [eval_by_coefficients _ _ _ d hd₁, eval_by_coefficients _ _ _ d hd₂]
    simp only [map_sum, map_mul, map_pow, Complex.conj_ofReal]
    simp_rw [coefficients_of_witness s w i K l h a b]
  · have hl : l ∉ (s i).coefficientLabels K := fun hh => h (Finset.mem_union_left _ hh)
    have hn : -l ∉ (s i).coefficientLabels K := fun hh =>
      h (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-l,hh,neg_neg l⟩))
    simp only [decodePinCells, dite_eq_right hl, dite_eq_right hn]
    simp [CellPoly.zero, CellPoly.eval]

/-- Install one pin field in both paper slots using the data's physical boxes. -/
def withFields (D : CellLayerData k C nE nM) (F : Fin k → CellMatField D.mesh.count) :
    CellLayerData k C nE nM :=
  { D with
    pinValues := F
    cert := {D.cert with pin := fun i => (F i).field D.mesh.box D.azimuthOrder} }

def withPins (s : Layout P k n) (w : Tensor P) (D : CellLayerData k C nE nM)
    (count : D.mesh.count = n) : CellLayerData k C nE nM :=
  withFields D (fun i => cast (congrArg CellMatField count.symm) (decodePinCells (s i) w))

/-- The packed pin check supplies all pin-specific conditions of the paper
instance on the existing certified cell mesh. -/
theorem isPinInstance_of_witness (s : Layout P k n) (w : (certificate s).witness)
    (D : CellLayerData k C nE nM) (count : D.mesh.count = n) (mesh : IsCellMesh D.mesh) :
    Instance.IsPinInstance (withPins s w.val D count) := by
  subst n
  exact ⟨mesh, rfl, fun i => conjugateClosed_of_witness s w D.mesh.box i⟩

end
end AlpogeBuckmaster.Translation.InstanceDataPins
