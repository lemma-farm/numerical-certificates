import Translation.RowGram

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates MeasureTheory Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open Breakdown.CertCell.Assembly
open CellPolynomials
noncomputable section

private theorem flatMoment_eq (K : CellBox) (hK : IsCellBox K) {d : ℕ}
    (i j p q : Fin (d+1)) :
    (verticalMoments d .here (.next .here)).eval (endpoints K.r₁ K.r₂) (pairCoord i j) *
      (verticalMoments d .here (.next .here)).eval (endpoints K.z₁ K.z₂) (pairCoord p q) =
      ∫ x in K.rect, K.refR x.1 ^ (i.val+j.val) * K.refZ x.2 ^ (p.val+q.val) := by
  rw [verticalMoments_integral _ hK.r_order.2, verticalMoments_integral _ hK.z_order.2,
    intervalIntegral.integral_of_le hK.r_order.2.le, intervalIntegral.integral_of_le hK.z_order.2.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, Measure.volume_eq_prod]
  exact (setIntegral_prod_mul (fun t : ℝ => K.refR t ^ (i.val+j.val))
    (fun t : ℝ => K.refZ t ^ (p.val+q.val)) _ _).symm

private def flatMoment (K : CellBox) {d e : ℕ}
    (u : Fin (d+1) × Fin (d+1)) (v : Fin (e+1) × Fin (e+1)) : ℝ :=
  let i := u.1.castLE (show d+1 ≤ d+e+1 by omega)
  let j := v.1.castLE (show e+1 ≤ d+e+1 by omega)
  let p := u.2.castLE (show d+1 ≤ d+e+1 by omega)
  let q := v.2.castLE (show e+1 ≤ d+e+1 by omega)
  (verticalMoments (d+e) .here (.next .here)).eval (endpoints K.r₁ K.r₂) (pairCoord i j) *
    (verticalMoments (d+e) .here (.next .here)).eval (endpoints K.z₁ K.z₂) (pairCoord p q)

private def flatPairing (K : CellBox) (P Q : CellPoly) : ℂ :=
  ∑ u : Fin (P.deg+1) × Fin (P.deg+1), ∑ v : Fin (Q.deg+1) × Fin (Q.deg+1),
    (P.coef u.1 u.2 * starRingEnd ℂ (Q.coef v.1 v.2)) * flatMoment K u v

private def weightedTerm (K : CellBox) (P Q : CellPoly)
    (u : Fin (P.deg+1) × Fin (P.deg+1)) (v : Fin (Q.deg+1) × Fin (Q.deg+1)) (x : ℝ × ℝ) : ℂ :=
  (P.coef u.1 u.2 * starRingEnd ℂ (Q.coef v.1 v.2)) *
    ((K.refR x.1 ^ (u.1.val+v.1.val) * K.refZ x.2 ^ (u.2.val+v.2.val) : ℝ) : ℂ)

private theorem flatPairing_eq (K : CellBox) (hK : IsCellBox K) (P Q : CellPoly) :
    flatPairing K P Q = ∫ x in K.rect, P.eval K x * starRingEnd ℂ (Q.eval K x) := by
  have expand (x : ℝ × ℝ) :
      P.eval K x * starRingEnd ℂ (Q.eval K x) = ∑ u, ∑ v, weightedTerm K P Q u v x := by
    simp only [CellPoly.eval, map_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro q hq
    simp [weightedTerm, pow_add]
    ring
  have cont (u v) : Continuous (weightedTerm K P Q u v) := by
    unfold weightedTerm CellBox.refR CellBox.refZ
    fun_prop
  have integ {ι : Type} [Fintype ι] (f : ι → ℝ × ℝ → ℂ) (hf : ∀ i, Continuous (f i)) :
      (∫ x in K.rect, ∑ i, f i x) = ∑ i, ∫ x in K.rect, f i x :=
    integral_finsetSum _ fun i _ =>
      (hf i).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp_rw [expand]
  rw [integ _ (fun u => continuous_finsetSum _ fun v _ => cont u v)]
  simp_rw [integ _ (cont _), weightedTerm, integral_const_mul, integral_complex_ofReal]
  unfold flatPairing
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have moment : flatMoment K u v = ∫ x in K.rect,
      K.refR x.1 ^ (u.1.val+v.1.val) * K.refZ x.2 ^ (u.2.val+v.2.val) :=
    flatMoment_eq K hK (d := P.deg + Q.deg) (u.1.castLE (by omega)) (v.1.castLE (by omega))
      (u.2.castLE (by omega)) (v.2.castLE (by omega))
  rw [moment]

/-- The tail metric uses r dr on axis cells and dr on other cells. -/
def tailPairing (K : CellBox) (P Q : CellPoly) : ℂ :=
  if K.r₁ = 0 then polynomialPairing K P Q else flatPairing K P Q

theorem tailPairing_eq (K : CellBox) (hK : IsCellBox K) (P Q : CellPoly) :
    tailPairing K P Q =
      ∫ x in K.rect, (K.lineWeight x.1 : ℂ) * (P.eval K x * starRingEnd ℂ (Q.eval K x)) := by
  by_cases h : K.r₁ = 0
  · simpa [tailPairing, CellBox.lineWeight, h] using polynomialPairing_eq K hK P Q
  · simpa [tailPairing, CellBox.lineWeight, h] using flatPairing_eq K hK P Q

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {A : AssemblyEntry D R}

/-- Finite coefficient data for the resolved row-tail components. -/
abbrev TailPolys (A : AssemblyEntry D R) :=
  ∀ K, Fin (A.blocks K).rowCount → D.mesh.resolved K → Fin 12 → CellPoly

/-- The Gram reads the bulk polynomial almost everywhere. A bounded trace
may give the paper's pointwise values on the axis. -/
structure TailPolys.Matches (P : TailPolys A) : Prop where
  ae_eq : ∀ K i (ι : D.mesh.resolved K) j,
    (P K i ι j).eval (D.mesh.box K) =ᵐ[volume.restrict (D.mesh.box K).rect]
      (fun p => (A.blocks K).rowTailTest i ι.1 p j)
  norm_bound : ∀ K i (ι : D.mesh.resolved K) j,
    ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖(A.blocks K).rowTailTest i ι.1 p j‖ ≤ c

private theorem eval_continuous (K : CellBox) (P : CellPoly) : Continuous (P.eval K) := by
  unfold CellPoly.eval CellBox.refR CellBox.refZ
  fun_prop

theorem TailPolys.bounded_eval (box : CellBox) (P : CellPoly) :
    ∃ c : ℝ, ∀ p ∈ box.rect, ‖P.eval box p‖ ≤ c := by
  have comp : IsCompact box.rect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨c, hc⟩ := (comp.image (eval_continuous box P).norm).bddAbove
  exact ⟨c, fun p hp => hc ⟨p, hp, rfl⟩⟩

theorem TailPolys.bounded {P : TailPolys A} (h : P.Matches) (K : Fin D.mesh.count)
    (i : Fin (A.blocks K).rowCount) (ι : D.mesh.resolved K) (j : Fin 12) :
    IsBoundedOnCell D K (fun p => (A.blocks K).rowTailTest i ι.1 p j) :=
  ⟨(eval_continuous (D.mesh.box K) (P K i ι j)).aestronglyMeasurable.congr (h.ae_eq K i ι j),
    h.norm_bound K i ι j⟩

/-- The two tail Gram blocks use the strain slots 0–8 and the velocity slots 9–11. -/
def TailPolys.gram (P : TailPolys A) (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (strain : Bool) (i j : Fin (A.blocks K).rowCount) : ℂ :=
  ∑ c : Fin 12, if decide (c.val < 9) = strain then
    tailPairing (D.mesh.box K) (P K j ι c) (P K i ι c) else 0

theorem TailPolys.gram_eq {P : TailPolys A} (h : P.Matches) (mesh : IsCellMesh D.mesh)
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (strain : Bool)
    (i j : Fin (A.blocks K).rowCount) :
    P.gram K ι strain i j = tailGramPart D K (A.blocks K) strain ι.1 i j := by
  let box := D.mesh.box K
  let f (c : Fin 12) (p : ℝ × ℝ) : ℂ :=
    (box.lineWeight p.1 : ℂ) * ((P K j ι c).eval box p * starRingEnd ℂ ((P K i ι c).eval box p))
  have cont (c) : Continuous (f c) := by
    have hj := eval_continuous box (P K j ι c)
    have hi := eval_continuous box (P K i ι c)
    by_cases hb : box.r₁ = 0
    · simp only [f, CellBox.lineWeight, hb, ite_true]
      fun_prop
    · simp only [f, CellBox.lineWeight, hb, ite_false]
      fun_prop
  let g c p := if decide ((c : Fin 12).val < 9) = strain then f c p else 0
  have gcont c : Continuous (g c) := by
    by_cases hc : decide ((c : Fin 12).val < 9) = strain
    · simpa [g, hc] using cont c
    · simpa [g, hc] using (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : ℂ)))
  calc
    _ = ∑ c : Fin 12, ∫ p in box.rect, g c p := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : decide (c.val < 9) = strain
      · simpa [hc, g, f, box] using
          tailPairing_eq box (mesh.box_valid K) (P K j ι c) (P K i ι c)
      · simp [hc, g]
    _ = ∫ p in box.rect, ∑ c, g c p :=
      (integral_finsetSum _ fun c _ =>
        (gcont c).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).symm
    _ = _ := by
      apply integral_congr_ae
      have htest (a : Fin (A.blocks K).rowCount) : ∀ᵐ p ∂(volume.restrict box.rect),
          ∀ c, (P K a ι c).eval box p = (A.blocks K).rowTailTest a ι.1 p c :=
        ae_all_iff.mpr fun c => h.ae_eq K a ι c
      filter_upwards [htest i, htest j] with p hi hj
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : decide (c.val < 9) = strain <;> simp [g, f, hc, box, hi c, hj c, mul_comm]

end
end AlpogeBuckmaster.Translation.AssemblyRows
