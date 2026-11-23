import Translation.AssemblyEliminationPairing

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open Breakdown.CertCell Assembly Breakdown.CellCert.CellAnalysis
open CellPolynomials MeasureTheory Matrix
noncomputable section

abbrev Coeff (d : ℕ) := Fin (d + 1) → Fin (d + 1) → ℂ

def ofCoeff (c : Coeff d) : CellPoly := ⟨d, c⟩

def eval (box : CellBox) (c : Coeff d) : Field :=
  fun p => ∑ i : Fin (d+1), ∑ j : Fin (d+1), c i j * (box.refR p.1 : ℂ)^i.val * (box.refZ p.2 : ℂ)^j.val

theorem ofCoeff_eval (box : CellBox) (c : Coeff d) :
    (ofCoeff c).eval box = eval box c := rfl

private theorem eval_sum {I : Type} [Fintype I] (box : CellBox) (c : I → Coeff d) (p : ℝ × ℝ) :
    eval box (∑ i, c i) p = ∑ i, eval box (c i) p := by
  simp only [eval, Finset.sum_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem eval_scale (box : CellBox) (a : ℂ) (c : Coeff d) (p : ℝ × ℝ) :
    eval box (a • c) p = a * eval box c p := by
  simp [eval, Finset.mul_sum, mul_assoc]

private theorem eval_add (box : CellBox) (a b : Coeff d) (p : ℝ × ℝ) :
    eval box (a + b) p = eval box a p + eval box b p := by
  simp [eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem eval_sub (box : CellBox) (a b : Coeff d) (p : ℝ × ℝ) :
    eval box (a - b) p = eval box a p - eval box b p := by
  simp [eval, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem eval_zero (box : CellBox) (p : ℝ × ℝ) : eval box (0 : Coeff d) p = 0 := by
  simp [eval]

private def pad (c : Coeff d) : Coeff (d + 1) :=
  Fin.lastCases 0 (fun i => Fin.lastCases 0 (c i))

private def shiftR (c : Coeff d) : Coeff (d + 1) :=
  Fin.cases 0 (fun i => Fin.lastCases 0 (c i))

private theorem eval_pad (box : CellBox) (c : Coeff d) (p : ℝ × ℝ) :
    eval box (pad c) p = eval box c p := by
  simp [eval, pad, Fin.sum_univ_castSucc]

private theorem eval_shiftR (box : CellBox) (c : Coeff d) (p : ℝ × ℝ) :
    eval box (shiftR c) p = (box.refR p.1 : ℂ) * eval box c p := by
  -- Split the radial index at zero and the height index at its last value.
  unfold eval
  rw [Fin.sum_univ_succ]
  simp only [shiftR, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, Finset.mul_sum]
  simp_rw [Fin.sum_univ_castSucc (n := d+1)]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero, Fin.val_castSucc,
    Fin.val_succ, pow_succ]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def mulRadius (box : CellBox) (c : Coeff d) : Coeff (d + 1) :=
  (((box.r₂ + box.r₁) / 2 : ℝ) : ℂ) • pad c + (((box.r₂ - box.r₁) / 2 : ℝ) : ℂ) • shiftR c

private theorem eval_mulRadius (box : CellBox) (valid : IsCellBox box) (c : Coeff d) (p : ℝ × ℝ) :
    eval box (mulRadius box c) p = (p.1 : ℂ) * eval box c p := by
  rw [mulRadius, eval_add, eval_scale, eval_scale, eval_pad, eval_shiftR, ← mul_assoc, ← add_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 2
  unfold CellBox.refR
  field_simp [sub_ne_zero.mpr valid.r_order.2.ne']
  ring

/-- Coefficients of the nine turned slots. Multiplication by physical radius
adds one to the reference radial degree. -/
def turned (box : CellBox) (m : ℤ) (U : Fin 12 → Coeff d) (j : Fin 9) : Coeff (d + 1) :=
  pad (U (gradSlot j)) +
    if j.val % 3 = 1 then
      mulRadius box (∑ b : Fin 3,
        (starRingEnd ℂ) ((turnMatrix m)⁻¹ b ⟨j.val / 3, by omega⟩) • U ⟨9 + b.val, by omega⟩)
    else 0

theorem turned_eval (box : CellBox) (valid : IsCellBox box) (m : ℤ)
    (U : Fin 12 → Coeff d) (p : ℝ × ℝ) (j : Fin 9) :
    (ofCoeff (turned box m U j)).eval box p = turnedVec m p (fun b => (ofCoeff (U b)).eval box p) j := by
  change eval box (turned box m U j) p = turnedVec m p (fun b => eval box (U b) p) j
  rw [turned, turnedVec, eval_add, eval_pad]
  split_ifs with h
  · rw [eval_mulRadius box valid, eval_sum]
    simp_rw [eval_scale]
  · rw [eval_zero]


/-- All four source tables share the same reference-coordinate basis.
The row index and variable index are the actual cell-block axes. -/
structure BandFields (V : Type) (rows degree : ℕ) where
  potential : (ℤ × ℤ) → V → Fin 12 → Coeff degree
  pairing : (ℤ × ℤ) → V → Fin 12 → Coeff degree
  map : (ℤ × ℤ) → V → Fin 12 → Coeff degree
  row : Fin rows → (ℤ × ℤ) → Fin 12 → Coeff degree

variable {D : CellLayerData k C nE nM}
variable {V : Type} {B : CellBlocks V}

structure BandFields.Matches (P : BandFields V B.rowCount d) (box : CellBox) (band : Finset (ℤ × ℤ)) : Prop where
  potential : ∀ ι ∈ band, ∀ v j p, B.potentialSource ι v p j = eval box (P.potential ι v j) p
  pairing : ∀ ι ∈ band, ∀ v j p, B.pairingSource ι v p j = eval box (P.pairing ι v j) p
  map : ∀ ι ∈ band, ∀ v j p, B.bandMap ι v p j = eval box (P.map ι v j) p
  row : ∀ ι ∈ band, ∀ i j p, B.rowBand i ι p j = eval box (P.row i ι j) p

/-- Install the four polynomial-backed fields without changing their finite axes. -/
def BandFields.withFields (B : CellBlocks V) (P : BandFields V B.rowCount d) (box : CellBox) :
    CellBlocks V :=
  { B with
    potentialSource := fun ι v p j => eval box (P.potential ι v j) p
    pairingSource := fun ι v p j => eval box (P.pairing ι v j) p
    bandMap := fun ι v p j => eval box (P.map ι v j) p
    rowBand := fun i ι p j => eval box (P.row i ι j) p }

theorem BandFields.withFields_matches (B : CellBlocks V) (P : BandFields V B.rowCount d) (box : CellBox)
    (band : Finset (ℤ × ℤ)) : P.Matches (B := P.withFields B box) box band :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

def BandFields.sourcePoly (P : BandFields V rows d) (box : CellBox) (m : ℤ)
    (ι : ℤ × ℤ) (v : V) (j : Fin 9) : Coeff (d + 1) :=
  turned box m (fun b => P.potential ι v b + P.pairing ι v b) j

def BandFields.errorPoly (P : BandFields V rows d) (box : CellBox) (m : ℤ)
    (ι : ℤ × ℤ) (w : ℝ) (v : V) (j : Fin 9) : Coeff (d + 1) :=
  P.sourcePoly box m ι v j - (w : ℂ) • pad (P.map ι v (gradSlot j))

theorem sourcePoly_eval (P : BandFields V rows d) (box : CellBox) (valid : IsCellBox box)
    (m : ℤ) (ι : ℤ × ℤ) (v : V) (p : ℝ × ℝ) (j : Fin 9) :
    (ofCoeff (P.sourcePoly box m ι v j)).eval box p =
      turnedVec m p (fun b => eval box (P.potential ι v b) p + eval box (P.pairing ι v b) p) j := by
  rw [BandFields.sourcePoly, turned_eval box valid]
  simp only [show ∀ b, (ofCoeff (P.potential ι v b + P.pairing ι v b)).eval box p =
    eval box (P.potential ι v b) p + eval box (P.pairing ι v b) p from fun _ => eval_add ..]

theorem errorPoly_eval (P : BandFields V rows d) (box : CellBox) (m : ℤ)
    (ι : ℤ × ℤ) (w : ℝ) (v : V) (p : ℝ × ℝ) (j : Fin 9) :
    (ofCoeff (P.errorPoly box m ι w v j)).eval box p =
      (ofCoeff (P.sourcePoly box m ι v j)).eval box p -
        (w : ℂ) * (ofCoeff (P.map ι v (gradSlot j))).eval box p := by
  change eval box (P.errorPoly box m ι w v j) p = _
  rw [BandFields.errorPoly, eval_sub, eval_scale, eval_pad]
  rfl

theorem BandFields.bounded (K : Fin D.mesh.count) (P : BandFields V B.rowCount d)
    (matchFields : P.Matches (B := B) (D.mesh.box K) (D.mesh.band K))
    (ι : ℤ × ℤ) (hi : ι ∈ D.mesh.band K) (j : Fin 12) :
    (∀ v, IsBoundedOnCell D K (fun p => B.potentialSource ι v p j)) ∧
    (∀ v, IsBoundedOnCell D K (fun p => B.pairingSource ι v p j)) ∧
    (∀ v, IsBoundedOnCell D K (fun p => B.bandMap ι v p j)) ∧
    (∀ i, IsBoundedOnCell D K (fun p => B.rowBand i ι p j)) := by
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun i => ?_⟩
  · simpa only [matchFields.potential ι hi, ofCoeff_eval] using bounded_poly K (ofCoeff (P.potential ι v j))
  · simpa only [matchFields.pairing ι hi, ofCoeff_eval] using bounded_poly K (ofCoeff (P.pairing ι v j))
  · simpa only [matchFields.map ι hi, ofCoeff_eval] using bounded_poly K (ofCoeff (P.map ι v j))
  · simpa only [matchFields.row ι hi, ofCoeff_eval] using bounded_poly K (ofCoeff (P.row i ι j))

theorem turnedVec_linear {V : Type} [Fintype V] (m : ℤ) (p : ℝ × ℝ)
    (U : V → Fin 12 → ℂ) (x : V → ℂ) (j : Fin 9) :
    turnedVec m p (fun b => ∑ v, x v * U v b) j = ∑ v, x v * turnedVec m p (U v) j := by
  unfold turnedVec
  split_ifs
  · simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · simp

theorem bandMap_eval [Fintype V] (K : Fin D.mesh.count)
    (P : BandFields V B.rowCount d) (h : P.Matches (B := B) (D.mesh.box K) (D.mesh.band K))
    (ι : ℤ × ℤ) (hi : ι ∈ D.mesh.band K) (x : V → ℂ) (p : ℝ × ℝ) (j : Fin 9) :
    linearField (B.bandMap ι) x p (gradSlot j) =
      cellLinear (fun v => (ofCoeff (P.map ι v (gradSlot j))).eval (D.mesh.box K)) x p := by
  simp only [linearField, cellLinear, h.map ι hi, ofCoeff_eval]

theorem turnedSource_eval [Fintype V] (K : Fin D.mesh.count)
    (P : BandFields V B.rowCount d) (h : P.Matches (B := B) (D.mesh.box K) (D.mesh.band K))
    (valid : IsCellBox (D.mesh.box K)) (ι : ℤ × ℤ) (hi : ι ∈ D.mesh.band K)
    (x : V → ℂ) (p : ℝ × ℝ) (j : Fin 9) :
    turnedSource D B ι x p j =
      cellLinear (fun v => (ofCoeff (P.sourcePoly (D.mesh.box K) (labelAzimuth D.azimuthOrder ι)
        ι v j)).eval (D.mesh.box K)) x p := by
  unfold turnedSource sourceSum
  simp only [linearField, h.potential ι hi, h.pairing ι hi, ← Finset.sum_add_distrib, ← mul_add]
  rw [turnedVec_linear]
  simp only [cellLinear, sourcePoly_eval _ _ valid]

theorem bandError_eval [Fintype V] (K : Fin D.mesh.count)
    (P : BandFields V B.rowCount d) (h : P.Matches (B := B) (D.mesh.box K) (D.mesh.band K))
    (valid : IsCellBox (D.mesh.box K)) (ι : ℤ × ℤ) (hi : ι ∈ D.mesh.band K)
    (x : V → ℂ) (p : ℝ × ℝ) (j : Fin 9) :
    turnedSource D B ι x p j - (B.bandWeight ι (gradSlot j) : ℂ) *
        linearField (B.bandMap ι) x p (gradSlot j) =
      cellLinear (fun v => (ofCoeff (P.errorPoly (D.mesh.box K) (labelAzimuth D.azimuthOrder ι)
        ι (B.bandWeight ι (gradSlot j)) v j)).eval (D.mesh.box K)) x p := by
  rw [turnedSource_eval K P h valid ι hi, bandMap_eval K P h ι hi]
  simp only [cellLinear, errorPoly_eval]
  simp [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub, mul_left_comm]

theorem coeffColumn_zero {U : Type} [Fintype V] [Fintype U] (box : CellBox)
    (P : V → Coeff d) (M : Matrix V U ℂ)
    (h : ∀ u, (∑ v, M v u • P v) = 0) (z : U → ℂ) (p : ℝ × ℝ) :
    cellLinear (fun v => (ofCoeff (P v)).eval box) (M *ᵥ z) p = 0 := by
  unfold cellLinear mulVec dotProduct
  simp_rw [ofCoeff_eval, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u, z u * eval box (∑ v, M v u • P v) p := by
      apply Finset.sum_congr rfl
      intro u _
      rw [eval_sum]
      simp_rw [eval_scale, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = 0 := by simp [h, eval_zero]

end
end AlpogeBuckmaster.Translation.AssemblyElimination
