import Translation.AssemblyEliminationFields

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open Breakdown.CertCell Assembly Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open CellPolynomials MeasureTheory Matrix
noncomputable section

variable {D : CellLayerData k C nE nM} {V : Type}

theorem form_add [Fintype V] (A B : Matrix V V ℂ) (x : V → ℂ) :
    quadFormValue (A + B) x = quadFormValue A x + quadFormValue B x := by
  simp [quadFormValue, add_mulVec, dotProduct_add]

theorem form_sub [Fintype V] (A B : Matrix V V ℂ) (x : V → ℂ) :
    quadFormValue (A - B) x = quadFormValue A x - quadFormValue B x := by
  simp [quadFormValue, sub_mulVec, dotProduct_sub]

theorem form_restrict {U : Type} [Fintype V] [Fintype U]
    (E : Matrix V U ℂ) (A : Matrix V V ℂ) (x : U → ℂ) :
    quadFormValue (Eᴴ * A * E) x = quadFormValue A (E *ᵥ x) := by
  unfold quadFormValue
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

private def pairingMatrix (box : CellBox) (F G : V → CellPoly) : Matrix V V ℂ :=
  fun i j => polynomialPairing box (F j) (G i)

private theorem pairingMatrix_value [Fintype V] (box : CellBox) (valid : IsCellBox box)
    (F G : V → CellPoly) (x : V → ℂ) :
    quadFormValue (pairingMatrix box F G) x =
      (cellPair box (cellLinear (fun d => (F d).eval box) x)
        (cellLinear (fun d => (G d).eval box) x)).re := by
  rw [cellPair_quad _ _ _ (fun d => cellPoly_continuous _ _) (fun d => cellPoly_continuous _ _)]
  simp_rw [cellPair_eval box valid]
  rfl

private theorem form_real_smul [Fintype V] (a : ℝ) (A : Matrix V V ℂ) (x : V → ℂ) :
    quadFormValue ((a : ℂ) • A) x = a * quadFormValue A x := by
  simp [quadFormValue, smul_mulVec, dotProduct_smul, Complex.mul_re]

private theorem form_sum {ι : Type} [Fintype V] (s : Finset ι) (A : ι → Matrix V V ℂ) (x : V → ℂ) :
    quadFormValue (∑ i ∈ s, A i) x = ∑ i ∈ s, quadFormValue (A i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadFormValue]
  | insert _ _ hi ih => simp [Finset.sum_insert hi, form_add, ih]

def bandMatrix (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (B : CellBlocks V) (P : BandFields V B.rowCount d) : Matrix V V ℂ :=
  let box := D.mesh.box K
  ∑ ι ∈ D.mesh.band K, ∑ j : Fin 9,
    let m := labelAzimuth D.azimuthOrder ι
    let w := B.bandWeight ι (gradSlot j)
    let M v := ofCoeff (P.map ι v (gradSlot j))
    let S v := ofCoeff (P.sourcePoly box m ι v j)
    let E v := ofCoeff (P.errorPoly box m ι w v j)
    (w : ℂ) • pairingMatrix box M M - (2 : ℂ) • pairingMatrix box S M -
      (((w * B.bandSlack)⁻¹ : ℝ) : ℂ) • pairingMatrix box E E

def finiteBandGram (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (B : CellBlocks V) (P : BandFields V B.rowCount d) : Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ :=
  let box := D.mesh.box K
  fun i i' => ∑ ι ∈ D.mesh.band K, ∑ j : Fin 9,
    let W r := ofCoeff (turned box (labelAzimuth D.azimuthOrder ι) (P.row r ι) j)
    polynomialPairing box (W i') (W i) / (B.bandWeight ι (gradSlot j) : ℂ)

def bandRowMatrix (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (B : CellBlocks V) (P : BandFields V B.rowCount d) : Matrix (Fin B.rowCount) V ℂ :=
  let box := D.mesh.box K
  fun i v => ∑ ι ∈ D.mesh.band K, ∑ j : Fin 9,
    let W := ofCoeff (turned box (labelAzimuth D.azimuthOrder ι) (P.row i ι) j)
    polynomialPairing box (ofCoeff (P.map ι v (gradSlot j))) W

def eliminatedRowMatrix [Fintype V] (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (B : CellBlocks V) (P : BandFields V B.rowCount d) (inv : Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ) :
    Matrix V V ℂ :=
  let M := B.rowMap - bandRowMatrix D K B P
  Mᴴ * inv * M

private theorem integrable (box : CellBox) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (h : Continuous f) : IntegrableOn f box.rect :=
  h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem bandMatrix_value [Fintype V] (K : Fin D.mesh.count) (B : CellBlocks V)
    (P : BandFields V B.rowCount d) (valid : IsCellBox (D.mesh.box K))
    (h : P.Matches (B := B) (D.mesh.box K) (D.mesh.band K)) (x : V → ℂ) :
    quadFormValue (bandMatrix D K B P) x = bandEliminated D K B x := by
  let box := D.mesh.box K
  unfold bandMatrix bandEliminated
  rw [form_sum]
  apply Finset.sum_congr rfl
  intro ι hi
  let m := labelAzimuth D.azimuthOrder ι
  let w j := B.bandWeight ι (gradSlot j)
  let M j v := ofCoeff (P.map ι v (gradSlot j))
  let S j v := ofCoeff (P.sourcePoly box m ι v j)
  let E j v := ofCoeff (P.errorPoly box m ι (w j) v j)
  let F j := cellLinear (fun v => (M j v).eval box) x
  let G j := cellLinear (fun v => (S j v).eval box) x
  let H j := cellLinear (fun v => (E j v).eval box) x
  have em (p j) : linearField (B.bandMap ι) x p (gradSlot j) = F j p :=
    bandMap_eval K P h ι hi x p j
  have es (p j) : turnedSource D B ι x p j = G j p :=
    turnedSource_eval K P h valid ι hi x p j
  have ee (p j) : turnedSource D B ι x p j -
      (w j : ℂ) * linearField (B.bandMap ι) x p (gradSlot j) = H j p :=
    bandError_eval K P h valid ι hi x p j
  have hF j : Continuous (F j) := cellLinear_continuous (fun _ => cellPoly_continuous _ _) x
  have hG j : Continuous (G j) := cellLinear_continuous (fun _ => cellPoly_continuous _ _) x
  have hH j : Continuous (H j) := cellLinear_continuous (fun _ => cellPoly_continuous _ _) x
  have hr : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) := by fun_prop
  have cross j : (cellPair box (G j) (F j)).re = ∫ p in box.rect,
      p.1 * (starRingEnd ℂ (F j p) * G j p).re := by
    let f (p : ℝ × ℝ) := (p.1 : ℂ) * (G j p * starRingEnd ℂ (F j p))
    have hc : Continuous f := hr.mul ((hG j).mul (Complex.continuous_conj.comp (hF j)))
    calc
      (cellPair box (G j) (F j)).re = (∫ p in box.rect, f p).re := rfl
      _ = ∫ p in box.rect, (f p).re := (integral_re (integrable box hc)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with p
        simp [f, Complex.mul_re, mul_comm]
  let a j (p : ℝ × ℝ) := w j * (p.1 * ‖F j p‖ ^ 2)
  let b j (p : ℝ × ℝ) := 2 * (p.1 * (starRingEnd ℂ (F j p) * G j p).re)
  let c j (p : ℝ × ℝ) := (w j * B.bandSlack)⁻¹ * (p.1 * ‖H j p‖ ^ 2)
  have assemble (p : ℝ × ℝ) :
    p.1 * (∑ j, B.bandWeight ι (gradSlot j) * ‖linearField (B.bandMap ι) x p (gradSlot j)‖ ^ 2
      - 2 * (∑ j, starRingEnd ℂ (linearField (B.bandMap ι) x p (gradSlot j)) *
        turnedSource D B ι x p j).re
      - ∑ j, ‖turnedSource D B ι x p j -
        (B.bandWeight ι (gradSlot j) : ℂ) * linearField (B.bandMap ι) x p (gradSlot j)‖ ^ 2 /
          (B.bandWeight ι (gradSlot j) * B.bandSlack)) = ∑ j, (a j p - b j p - c j p) := by
    simp only [em, es, Complex.re_sum, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a, b, c]
    have he : G j p - (w j : ℂ) * F j p = H j p := by
      rw [← es, ← em]
      exact ee p j
    change p.1 * (w j * ‖F j p‖ ^ 2) - p.1 * (2 * (starRingEnd ℂ (F j p) * G j p).re) -
      p.1 * (‖G j p - (w j : ℂ) * F j p‖ ^ 2 / (w j * B.bandSlack)) = _
    rw [he, div_eq_mul_inv]
    ring
  have ha j : IntegrableOn (a j) box.rect :=
    integrable box (continuous_const.mul (continuous_fst.mul ((hF j).norm.pow 2)))
  have hb j : IntegrableOn (b j) box.rect := by
    apply integrable
    exact continuous_const.mul (continuous_fst.mul (Complex.continuous_re.comp
      ((Complex.continuous_conj.comp (hF j)).mul (hG j))))
  have hc j : IntegrableOn (c j) box.rect :=
    integrable box (continuous_const.mul (continuous_fst.mul ((hH j).norm.pow 2)))
  simp_rw [assemble]
  rw [form_sum]
  have intsum : (∫ p in box.rect, ∑ j, (a j p - b j p - c j p)) =
      ∑ j, ∫ p in box.rect, (a j p - b j p - c j p) :=
    integral_finsetSum _ (f := fun j p => a j p - b j p - c j p)
      (fun j _ => ((ha j).sub (hb j)).sub (hc j))
  change _ = ∫ p in box.rect, ∑ j, (a j p - b j p - c j p)
  rw [intsum]
  apply Finset.sum_congr rfl
  intro j _
  have split : (∫ p in box.rect, a j p - b j p - c j p) =
      (∫ p in box.rect, a j p) - (∫ p in box.rect, b j p) - (∫ p in box.rect, c j p) :=
    (integral_sub ((ha j).sub (hb j)) (hc j)).trans
      (congrArg (fun v => v - ∫ p in box.rect, c j p) (integral_sub (ha j) (hb j)))
  rw [split]
  simp only [form_sub, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, form_real_smul,
    pairingMatrix_value _ valid]
  change w j * (cellPair box (F j) (F j)).re - 2 * (cellPair box (G j) (F j)).re -
    (w j * B.bandSlack)⁻¹ * (cellPair box (H j) (H j)).re = _
  rw [cross j, cellPair_real, cellPair_real]
  simp only [a, b, c, integral_const_mul]

theorem finiteBandGram_eq (K : Fin D.mesh.count) (B : CellBlocks V)
    (P : BandFields V B.rowCount d) (valid : IsCellBox (D.mesh.box K))
    (h : P.Matches (B := B) (D.mesh.box K) (D.mesh.band K)) :
    finiteBandGram D K B P = bandGram D K B := by
  let box := D.mesh.box K
  ext i i'
  change (∑ ι ∈ D.mesh.band K, _) = _
  unfold bandGram
  apply Finset.sum_congr rfl
  intro ι hi
  let W r j := ofCoeff (turned box (labelAzimuth D.azimuthOrder ι) (P.row r ι) j)
  have ev (r p j) : turnedRowBand D B r ι p j = (W r j).eval box p := by
    rw [turnedRowBand, show B.rowBand _ ι p = fun b => eval box (P.row _ ι b) p from
      funext (fun b => h.row ι hi _ b p)]
    simp [W, turned_eval box valid, ofCoeff_eval]
  simp_rw [ev, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [← cellPair_eval _ valid]
    unfold cellPair
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards with p
    ring
  · intro j _
    apply integrable
    have h₁ := cellPoly_continuous (W i j) box
    have h₂ := cellPoly_continuous (W i' j) box
    have hr : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) := by fun_prop
    exact hr.mul (((Complex.continuous_conj.comp h₁).mul h₂).div_const _)

theorem bandRowMatrix_value [Fintype V] (K : Fin D.mesh.count) (B : CellBlocks V)
    (P : BandFields V B.rowCount d) (valid : IsCellBox (D.mesh.box K))
    (h : P.Matches (B := B) (D.mesh.box K) (D.mesh.band K)) (x : V → ℂ) :
    bandRowMatrix D K B P *ᵥ x =
      fun i => ∑ ι ∈ D.mesh.band K, ∫ p in (D.mesh.box K).rect,
        (p.1 : ℂ) * ∑ j : Fin 9, linearField (B.bandMap ι) x p (gradSlot j) *
          starRingEnd ℂ (turnedRowBand D B i ι p j) := by
  let box := D.mesh.box K
  ext i
  unfold mulVec dotProduct
  change (∑ v, (∑ ι ∈ D.mesh.band K, ∑ j : Fin 9, _) * x v) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ι hi
  rw [Finset.sum_comm]
  let W j := ofCoeff (turned box (labelAzimuth D.azimuthOrder ι) (P.row i ι) j)
  let M j v := ofCoeff (P.map ι v (gradSlot j))
  have ev (p j) : turnedRowBand D B i ι p j = (W j).eval box p := by
    rw [turnedRowBand, show B.rowBand _ ι p = fun b => eval box (P.row _ ι b) p from
      funext (fun b => h.row ι hi _ b p)]
    simp [W, turned_eval box valid, ofCoeff_eval]
  have em (p j) : linearField (B.bandMap ι) x p (gradSlot j) =
      cellLinear (fun v => (M j v).eval box) x p := by
    exact bandMap_eval K P h ι hi x p j
  simp_rw [ev, em, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    change (∑ v, polynomialPairing box (M j v) (W j) * x v) =
      cellPair box (cellLinear (fun v => (M j v).eval box) x) ((W j).eval box)
    rw [cellPair_linear_left _ _ _ (fun _ => cellPoly_continuous _ _) (cellPoly_continuous _ _) x]
    apply Finset.sum_congr rfl
    intro v _
    rw [cellPair_eval box valid (M j v) (W j), mul_comm]
  · intro j _
    apply integrable
    have hW := cellPoly_continuous (W j) box
    have hM := cellLinear_continuous (fun v => cellPoly_continuous (M j v) box) x
    have hr : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) := by fun_prop
    exact hr.mul (hM.mul (Complex.continuous_conj.comp hW))

theorem eliminatedRowMatrix_value [Fintype V] (K : Fin D.mesh.count) (B : CellBlocks V)
    (P : BandFields V B.rowCount d) (valid : IsCellBox (D.mesh.box K))
    (h : P.Matches (B := B) (D.mesh.box K) (D.mesh.band K)) (x : V → ℂ) :
    quadFormValue (eliminatedRowMatrix D K B P B.rowFull⁻¹) x = rowsEliminated D K B x := by
  unfold eliminatedRowMatrix rowsEliminated Coupling.inverseWeightedSq Coupling.quadForm
  rw [form_restrict, sub_mulVec, bandRowMatrix_value K B P valid h]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyElimination
