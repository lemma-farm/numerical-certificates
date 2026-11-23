import Translation.WeightDerivativeBoundaryTransfer

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CellCert.GivenFields Breakdown.CertCell.Instance
open Filter Set
open scoped ContDiff Topology

noncomputable section

private theorem firstCell_eventually {l : List ℝ} (hs : l.Pairwise (· < ·))
    (h₀ : l.head? = some 0) : ∀ᶠ t in 𝓝 (0 : ℝ), cellIndex l t = 0 := by
  obtain ⟨tail, rfl⟩ : ∃ tail, l = 0 :: tail := by
    cases l with
    | nil => simp at h₀
    | cons a tail => exact ⟨tail, by simpa using h₀⟩
  have hpos (b : ℝ) (hb : b ∈ tail.dropLast) : 0 < b :=
    (List.pairwise_cons.mp hs).1 b (List.dropLast_subset _ hb)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ b ∈ tail.dropLast.toFinset, t < b :=
    tail.dropLast.toFinset.eventually_all.mpr fun b hb => gt_mem_nhds (hpos b (List.mem_toFinset.mp hb))
  filter_upwards [hev] with t ht
  unfold cellIndex
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro b hb
  simp [not_le.mpr (ht b (List.mem_toFinset.mpr hb))]

private theorem eval_atFirst_zero (p : MvPolynomial (Fin 2) ℂ) (x : ℝ) :
    MvPolynomial.eval ![0,(x : ℂ)] (atFirst 0 p) = MvPolynomial.eval ![0,(x : ℂ)] p := by
  change MvPolynomial.aeval ![0,(x : ℂ)] (MvPolynomial.bind₁ _ p) =
    MvPolynomial.aeval ![0,(x : ℂ)] p
  rw [MvPolynomial.aeval_bind₁]
  have args : (fun i : Fin 2 => MvPolynomial.aeval ![0,(x : ℂ)]
      (if i = 0 then MvPolynomial.C (0 : ℂ) else MvPolynomial.X 1)) = ![0,(x : ℂ)] := by
    funext i
    fin_cases i <;> simp
  exact congrArg (fun g : Fin 2 → ℂ => MvPolynomial.aeval g p) args

/-- Radial slices of the decayed scalar polynomial, with angular coordinate fixed. -/
def scalarRadialSlice (S : ChartScalar) (upper : Bool) (i j : ℕ) (x t : ℝ) : ℝ :=
  (1-t)^S.decay * (MvPolynomial.eval ![(t : ℂ),(x : ℂ)]
    ((if upper then S.upper else S.lower).piece i j)).re

theorem scalarCell_value_as_slice (P : ChartParams) (S : ChartScalar)
    (upper : Bool) (i j : ℕ) (y : Space) :
    (scalarCell P S upper i j).value y =
      scalarRadialSlice S upper i j ((heightJet upper).value y) (chartT P y) := by
  rw [scalarCell_value, heightJet_value]
  rfl

private theorem scalarRadialSlice_differentiable (S : ChartScalar) (upper : Bool) (i j : ℕ)
    (x t : ℝ) : DifferentiableAt ℝ (scalarRadialSlice S upper i j x) t := by
  have hpoly (p : MvPolynomial (Fin 2) ℂ) :
      DifferentiableAt ℝ (fun u : ℝ => MvPolynomial.eval ![(u : ℂ),(x : ℂ)] p) t := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simpa only [map_add] using hp.fun_add hq
    | mul_X p k hp =>
      have hk : DifferentiableAt ℝ (fun u : ℝ => ![(u : ℂ),(x : ℂ)] k) t := by
        fin_cases k
        · exact Complex.ofRealCLM.differentiableAt
        · exact differentiableAt_const _
      simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul hk
  exact ((differentiableAt_const _).fun_sub differentiableAt_id |>.pow _).fun_mul
    (Complex.reCLM.differentiableAt.comp t (hpoly _))

private theorem halfMesh {S : ChartScalar} (hS : IsJoinedScalar n S) (side : Bool) :
    IsTensorMesh (if side then S.upper else S.lower).mesh := by
  cases side
  · exact hS.lower.mesh
  · exact hS.upper.mesh

private theorem scalarRadialSlice_zero {S : ChartScalar} (hS : IsJoinedScalar n S) {c : ℂ}
    (hu : ∀ j < cellCount S.upper.mesh.xBreaks, atFirst 0 (S.upper.piece 0 j) = MvPolynomial.C c)
    (hl : ∀ j < cellCount S.lower.mesh.xBreaks, atFirst 0 (S.lower.piece 0 j) = MvPolynomial.C c)
    (side : Bool) {z : ℝ} (hz : z ∈ Icc 0 1) :
    let V := if side then S.upper else S.lower
    scalarRadialSlice S side 0 (cellIndex V.mesh.xBreaks z) z 0 = c.re := by
  intro V
  let j := cellIndex V.mesh.xBreaks z
  have hm : IsTensorMesh V.mesh := halfMesh hS side
  have hj : j < cellCount V.mesh.xBreaks :=
    (cellIndex_closedInterval hm.x_sorted hm.x_first hm.x_last hz).1
  have hflat : atFirst 0 (V.piece 0 j) = MvPolynomial.C c := by
    cases side
    · exact hl j hj
    · exact hu j hj
  change (1 - (0 : ℝ)) ^ S.decay * (MvPolynomial.eval ![((0 : ℝ) : ℂ), (z : ℂ)] (V.piece 0 j)).re = _
  simp only [sub_zero, one_pow, one_mul, Complex.ofReal_zero]
  rw [← eval_atFirst_zero, hflat, MvPolynomial.eval_C]

/-- On a positive ray the angular coordinate stays fixed even at the radial
origin of the first chart cell. Flatness gives the correct base value there. -/
theorem scalarEval_origin_fderiv_apply {P : ChartParams} (hL : 0 < P.L0) {S : ChartScalar}
    (hS : IsJoinedScalar n S) (hflat : IsFlatAtOrigin S)
    (hf : DifferentiableAt ℝ (S.eval P) 0) (v : Space) :
    let upper := upperSide v
    let x := selectedHeight v
    let j := cellIndex (selectedHalf S v).mesh.xBreaks x
    fderiv ℝ (S.eval P) 0 v = deriv (scalarRadialSlice S upper 0 j x) 0 * (‖v‖ / P.L0) := by
  intro upper x j
  let R (s : ℝ) := s * ‖v‖ / (s * ‖v‖ + P.L0)
  let q := scalarRadialSlice S upper 0 j x
  have hR : HasDerivAt R (‖v‖ / P.L0) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul_const ‖v‖
    refine (h.fun_div (h.add_const P.L0) (by simpa using hL.ne')).congr_deriv ?_
    simp only [id_eq, zero_mul, zero_add, one_mul, sub_zero]
    field_simp [hL.ne']
  have hz : R 0 = 0 := by simp [R]
  have hq : HasDerivAt q (deriv q 0) 0 :=
    (scalarRadialSlice_differentiable S upper 0 j x 0).hasDerivAt
  have hcomp : HasDerivWithinAt (q ∘ R) (deriv q 0 * (‖v‖ / P.L0)) (Ioi 0) 0 :=
    (hq.comp_of_eq 0 hR hz.symm).hasDerivWithinAt
  have hline : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hactual := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).hasDerivWithinAt (s := Ioi 0)
  have hx : x ∈ Icc 0 1 := selectedHeight_mem_unit v
  have idx0 (side : Bool) :
      let l := (if side then S.upper else S.lower).mesh.tBreaks
      ∀ᶠ t in 𝓝 (0 : ℝ), cellIndex l t = 0 :=
    firstCell_eventually (halfMesh hS side).t_sorted (halfMesh hS side).t_first
  obtain ⟨c, huflat, hlflat⟩ := hflat
  have value0 := scalarRadialSlice_zero hS huflat hlflat
  have base : (q ∘ R) 0 = (S.eval P ∘ fun s : ℝ => s • v) 0 := by
    have hzero : chartT P 0 = 0 := by simp [chartT]
    have hside : upperSide (0 : Space) = true := by simp [upperSide]
    have hheight : (heightJet true).value (0 : Space) = 0 := by simp [heightJet_value, heightRatio]
    have hcell : cellIndex S.upper.mesh.tBreaks 0 = 0 := (idx0 true).self_of_nhds
    simp only [Function.comp_apply, hz, zero_smul]
    rw [← selectedCell_value P S 0]
    simp only [selectedCell, selectedHalf, selectedHeight, hside, ite_true, hcell,
      scalarCell_value_as_slice, hheight, hzero]
    exact (value0 upper hx).trans (value0 true ⟨le_rfl, zero_le_one⟩).symm
  have germ : q ∘ R =ᶠ[𝓝[Ioi 0] (0 : ℝ)] (S.eval P ∘ fun s : ℝ => s • v) := by
    have ht : ∀ᶠ t in 𝓝 (R 0), cellIndex (if upper then S.upper else S.lower).mesh.tBreaks t = 0 := by
      rw [hz]
      exact idx0 upper
    have he := (hR.continuousAt.tendsto.eventually ht).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [he, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs hspos
    have hpos : 0 < s := hspos
    have normray : ‖s • v‖ = s * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    have coordray : (s • v) 2 = s * v 2 := by simp [PiLp.smul_apply]
    have hrad : chartT P (s • v) = R s := by simp [chartT, normray, R]
    have hheight : heightRatio (s • v) = heightRatio v := by
      simp only [heightRatio, normray, coordray]
      rw [mul_div_mul_left _ _ hpos.ne']
    have hside : upperSide (s • v) = upper := by
      simp [upperSide, upper, coordray, mul_nonneg_iff_of_pos_left hpos]
    have hheight' : selectedHeight (s • v) = x := by
      simp only [selectedHeight, hside, heightJet_value, hheight, x, upper]
    have hheight'' : (heightJet upper).value (s • v) = x := by
      simpa only [selectedHeight, hside] using hheight'
    change q (R s) = S.eval P (s • v)
    rw [← selectedCell_value P S (s • v)]
    simp only [q, selectedCell, selectedHalf, hside, hheight', scalarCell_value_as_slice,
      hrad, hs, hheight'']
    rfl
  exact UniqueDiffWithinAt.eq_deriv (Ioi 0) (uniqueDiffWithinAt_Ioi 0) hactual
    (hcomp.congr_of_eventuallyEq germ.symm base.symm)

/-- A closed-cell bound on the first radial row controls the total derivative
at the physical origin, including when it is nondifferentiable. -/
theorem scalarEval_origin_fderiv_le {P : ChartParams} (hL : 0 < P.L0) {S : ChartScalar}
    (hS : IsJoinedScalar n S) (hflat : IsFlatAtOrigin S) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ (upper : Bool) (j : ℕ), let l := (if upper then S.upper else S.lower).mesh.xBreaks
      j < cellCount l → ∀ x ∈ Icc (l.getD j 0) (l.getD (j+1) 0),
        |deriv (scalarRadialSlice S upper 0 j x) 0| ≤ P.L0 * B) :
    ‖fderiv ℝ (S.eval P) 0‖ ≤ B := by
  by_cases hd : DifferentiableAt ℝ (S.eval P) 0
  · apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro v
    let upper := upperSide v
    let x := selectedHeight v
    let l := (selectedHalf S v).mesh.xBreaks
    let j := cellIndex l x
    have hm : IsTensorMesh (selectedHalf S v).mesh := by
      unfold selectedHalf
      split
      · exact hS.upper.mesh
      · exact hS.lower.mesh
    obtain ⟨hj, hx⟩ := cellIndex_closedInterval hm.x_sorted hm.x_first hm.x_last
      (selectedHeight_mem_unit v)
    have h := scalarEval_origin_fderiv_apply hL hS hflat hd v
    change fderiv ℝ (S.eval P) 0 v = deriv (scalarRadialSlice S upper 0 j x) 0 * (‖v‖ / P.L0) at h
    rw [h, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ / P.L0)]
    calc
      _ ≤ (P.L0 * B) * (‖v‖ / P.L0) :=
        mul_le_mul_of_nonneg_right (bound upper j hj x hx) (by positivity)
      _ = B * ‖v‖ := by field_simp [hL.ne']
  · simpa only [fderiv_zero_of_not_differentiableAt hd, norm_zero] using hB

end
end AlpogeBuckmaster.Translation.WeightEnclosure
