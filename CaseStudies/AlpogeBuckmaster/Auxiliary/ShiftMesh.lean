import Auxiliary.RadialTables

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode MeasureTheory
noncomputable section

attribute [local irreducible] collectScalars

private def select (i j : ℤ) : ℝ := ((if i-j=0 then 1 else 0 : ℤ) : ℝ)

private theorem select_fin (i j : Fin n) : select i.val j.val = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [select, sub_eq_zero, h, show i.val = j.val ↔ i=j from Fin.ext_iff.symm]

private theorem single (v : Coord [n] → ℝ) (j : Fin n) :
    (∑ u : Coord [n], select (u 0).val j.val * v u) = v (vecCoord j) := by
  rw [sumVector]
  change (∑ i : Fin n, select i.val j.val * v (vecCoord i)) = _
  simp [select_fin, ite_mul]

theorem readAt_eval (w : Slot Γ (Vec n)) (j : ℕ) (env : Tuple Tensor Γ) (o : Coord []) :
    (readAt w j).eval env o = packedEntry (env.get w) 0 j := by
  change (∑ u : Coord [n], select (u 0).val j * env.get w u) = _
  by_cases h : j < n
  · simpa [packedEntry, h] using single (env.get w) (⟨j,h⟩ : Fin n)
  · have miss (u : Coord [n]) : select (u 0).val j = 0 := by
      have hu := (u 0).isLt
      have : ((u 0).val : ℤ) ≠ j := by change (u 0).val < n at hu; omega
      simp [select, sub_eq_zero, this]
    simp [miss, packedEntry, h]

/-- The mesh region ignores parameter, time, point and displacement. Fixing
their seeds to zero leaves every positive slack available for this region. -/
def meshTest (s : Layout) (ε : ℝ) : Tuple Tensor (Tests s) :=
  .cons (fun _ => ε) (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))

attribute [local irreducible] Region.Mem in
/-- Project the mesh and pointwise residuals of the actual assembled certificate
on the same input bindings. -/
theorem radial_checks_of_conclusion (s : Layout) (w : Tensor (Data s)) (x : Tuple Tensor (Tests s))
    (h : (certificate s).conclusion.Mem w x) : (meshChecks s).Mem w x ∧ (pointwiseChecks s).Mem w x := by
  simp only [certificate, Region.inter_mem] at h
  exact h.2.2.2.2

set_option maxHeartbeats 1800000 in
theorem mesh_of_witness (s : Layout) (w : Tensor (Data s))
    (pass : ∀ x, (certificate s).premise.Mem w x → (certificate s).conclusion.Mem w x)
    (ε : ℝ) (he : 0 < ε) : (meshChecks s).Mem w (meshTest s ε) := by
  have premise : (certificate s).premise.Mem w (meshTest s ε) := by
    change (∀ _ : Coord [], 0 < ε) ∧ True
    exact ⟨fun _ => he, trivial⟩
  exact @And.left ((meshChecks s).Mem w (meshTest s ε)) ((pointwiseChecks s).Mem w (meshTest s ε))
    (radial_checks_of_conclusion s w (meshTest s ε) (pass (meshTest s ε) premise))

private theorem knot_fits (s : Layout) : offKnot s + (s.shells+2) ≤ (Data s).shape.head! := by
  change _ ≤ ((offKnot s + (s.shells+2)) + (s.shells+2)) + (s.shells+2) + _
  omega

private theorem centre_fits (s : Layout) : offCentre s + (s.shells+2) ≤ (Data s).shape.head! := by
  change _ ≤ (offCentre s + (s.shells+2)) + (s.shells+2) + _
  omega

private theorem box_fits (s : Layout) : offBox s + (s.shells+2) ≤ (Data s).shape.head! := by
  change _ ≤ (offBox s + (s.shells+2)) + _
  omega

private def knots (s : Layout) (w : Tensor (Data s)) : Tensor (Vec (s.shells+2)) :=
  (slice (.here : Slot [Data s] _) (offKnot s)).eval (.cons w .nil)

private def height (s : Layout) (w : Tensor (Data s)) (offset : ℕ) : Tensor (Vec (s.shells+2)) :=
  (slice (.here : Slot [Data s] _) offset).eval (.cons w .nil)

private def origin : Coord [] := fun i => Fin.elim0 i

/-- Passing the mesh rows at every positive slack forces the encoded first knot
to be zero, every gap to be positive, and both height vectors to be nonnegative. -/
theorem mesh_geometry (s : Layout) (w : Tensor (Data s))
    (pass : ∀ ε : ℝ, 0 < ε → (meshChecks s).Mem w (meshTest s ε)) :
    0 < packedEntry w 0 (offStep s) ∧ packedEntry w (offKnot s) 0 = 0 ∧
    (∀ i < s.shells+1, packedEntry w (offKnot s) i < packedEntry w (offKnot s) (i+1)) ∧
    (∀ i ≤ s.shells+1, 0 ≤ packedEntry w (offCentre s) i) ∧
    (∀ i ≤ s.shells+1, 0 ≤ packedEntry w (offBox s) i) := by
  let r := knots s w
  let z : Fin (s.shells+2) := 0
  have hr (i : Fin (s.shells+2)) : r (vecCoord i) = packedEntry w (offKnot s) i :=
    slice_packedEntry (.here : Slot [Data s] _) (.cons w .nil) _ (knot_fits s) i
  constructor
  · calc
      0 < (readAt (.here : Slot [Data s] _) (offStep s)).eval (.cons w .nil) origin :=
        (pass 1 zero_lt_one).1 origin
      _ = _ := readAt_eval _ _ _ _
  constructor
  · have atZero (ε : ℝ) (he : 0 < ε) : 0 < -|r (vecCoord z)| + ε := by
      have h := (pass ε he).2.1 origin
      change 0 < ∑ j : Coord [s.shells+2], ∑ _ : Coord [],
        select (j 0).val 0 * (ε - Real.sqrt ((r j)^2)) at h
      simp only [Real.sqrt_sq_eq_abs] at h
      have inner (j : Coord [s.shells+2]) :
          (∑ _ : Coord [], select (j 0).val 0 * (ε-|r j|)) = select (j 0).val 0*(ε-|r j|) := by simp [Coord]
      simp_rw [inner] at h
      change 0 < ∑ j : Coord [s.shells+2], select (j 0).val z.val * (ε-|r j|) at h
      rw [single] at h
      linarith
    have h := (nonnegative_iff_positive_slack _).2 atZero
    have eq := abs_eq_zero.mp (le_antisymm (by linarith : |r (vecCoord z)| ≤ 0) (abs_nonneg _))
    exact (hr z).symm.trans eq
  constructor
  · intro i hi
    let lo : Fin (s.shells+2) := ⟨i,by omega⟩
    let up : Fin (s.shells+2) := ⟨i+1,by omega⟩
    have h := (pass 1 zero_lt_one).2.2.1 (vecCoord (⟨i,hi⟩ : Fin (s.shells+1)))
    change 0 < ∑ j : Coord [s.shells+2],
      (select (j 0).val ((i : ℤ)+1) - select (j 0).val i)*r j at h
    have hu : (i : ℤ)+1 = up.val := by simp [up]
    rw [hu] at h
    change 0 < ∑ j : Coord [s.shells+2],
      (select (j 0).val up.val - select (j 0).val lo.val)*r j at h
    simp only [sub_mul, Finset.sum_sub_distrib, single, hr] at h
    exact sub_pos.mp h
  have heights (offset : ℕ) (fits : offset + (s.shells+2) ≤ (Data s).shape.head!)
      (test : ∀ ε : ℝ, 0 < ε → ∀ i : Fin (s.shells+2),
        0 < ∑ j : Coord [s.shells+2], ∑ _ : Coord [],
          (height s w offset j + ε) * select i.val (j 0).val) :
      ∀ i ≤ s.shells+1, 0 ≤ packedEntry w offset i := by
    intro i hi
    let idx : Fin (s.shells+2) := ⟨i,by omega⟩
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have h := test ε he idx
    rw [sumVector] at h
    change 0 < ∑ j : Fin (s.shells+2), ∑ _ : Coord [],
      (height s w offset (vecCoord j) + ε) * select idx.val j.val at h
    simp [select_fin, Coord, mul_ite] at h
    have eq := slice_packedEntry (.here : Slot [Data s] _) (.cons w .nil) offset fits idx
    change height s w offset (vecCoord idx) = packedEntry w offset i at eq
    simpa only [eq] using h
  exact ⟨heights _ (centre_fits s) (fun ε he i => (pass ε he).2.2.2.1 (vecCoord i)),
    heights _ (box_fits s) (fun ε he i => (pass ε he).2.2.2.2.1 (vecCoord i))⟩

/-- The scalar cost computed from the same packed heights as the pointwise checks. -/
def packedMass (s : Layout) (w : Tensor (Data s)) (p offset : ℕ) : ℝ :=
  (mass s.shells p (.next .here) .here).eval
    (.cons (height s w offset) (.cons (knots s w) .nil)) origin

set_option maxHeartbeats 1800000 in
/-- The final two mesh rows compare computed costs with the gradient limits in
the scalar block of this very witness. -/
theorem mesh_masses (s : Layout) (w : Tensor (Data s))
    (pass : ∀ ε : ℝ, 0 < ε → (meshChecks s).Mem w (meshTest s ε)) :
    packedMass s w 2 (offCentre s) ≤ (packedEntry w 0 ScalarField.centreGrad.column)^2 ∧
    packedMass s w 3 (offBox s) ≤ (packedEntry w 0 ScalarField.boxGrad.column)^3 := by
  let entry (j : ℕ) := (readAt (.here : Slot [Data s] _) j).eval (.cons w .nil) origin
  have val (j : ℕ) : entry j = packedEntry w 0 j := readAt_eval _ _ _ _
  have weak (p offset j : ℕ) (check : ∀ ε : ℝ, 0 < ε →
      0 < ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
        ((entry j)^p - packedMass s w p offset + ε)) :
      packedMass s w p offset ≤ (packedEntry w 0 j)^p := by
    rw [← val]
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    simpa [Coord] using check
  exact ⟨weak 2 (offCentre s) ScalarField.centreGrad.column (fun ε he => (pass ε he).2.2.2.2.2.2.2.1 origin),
    weak 3 (offBox s) ScalarField.boxGrad.column (fun ε he => (pass ε he).2.2.2.2.2.2.2.2.1 origin)⟩

/-- Evaluate the radial envelope directly from a specified height block of the witness. -/
def packedEnvelope (s : Layout) (w : Tensor (Data s)) (offset : ℕ) (r : ℝ) : ℝ :=
  let env : Tuple Tensor [R0, Vec (s.shells+2), Vec (s.shells+2)] :=
    .cons (fun _ => r) (.cons (height s w offset) (.cons (knots s w) .nil))
  (envelope s.shells (.next .here) (.next (.next .here)) .here).eval env origin

/-- The numerical secant test on the whole ball generated by the packed step. -/
def SecantCheck (s : Layout) (w : Tensor (Data s)) (offset : ℕ) (f : Space3 → Space3) : Prop :=
  ∀ x seed : Space3, ∀ ε : ℝ, 0 < ε →
    let h := displacement (packedEntry w 0 (offStep s)) seed
    0 < packedEnvelope s w offset ‖x‖ * ‖h‖ - ‖f (x+h)-f x‖ + ε

/-- For the centre use p=2 and for the parameter box use p=3. All mesh,
height, step and scalar mass requirements are consequences of the mesh region. -/
theorem mesh_gradient_bounds (s : Layout) (w : Tensor (Data s))
    (pass : ∀ ε : ℝ, 0 < ε → (meshChecks s).Mem w (meshTest s ε))
    : (∀ centre, SecantCheck s w (offCentre s) centre →
        (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ centre x‖^2)) ≤
          ENNReal.ofReal ((packedEntry w 0 ScalarField.centreGrad.column)^2)) ∧
      (∀ box, SecantCheck s w (offBox s) box →
        (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ box x‖^3)) ≤
          ENNReal.ofReal ((packedEntry w 0 ScalarField.boxGrad.column)^3)) := by
  obtain ⟨hs, h0, gaps, cn, bn⟩ := mesh_geometry s w pass
  obtain ⟨cm, bm⟩ := mesh_masses s w pass
  have one (p : ℕ) (hp : 2 ≤ p) (offset : ℕ) (fits : offset+(s.shells+2) ≤ (Data s).shape.head!)
      (j : ScalarField) (f : Space3 → Space3) (hn : ∀ i ≤ s.shells+1, 0 ≤ packedEntry w offset i)
      (secant : SecantCheck s w offset f) (cost : packedMass s w p offset ≤ (packedEntry w 0 j.column)^p) :
      (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖^p)) ≤ ENNReal.ofReal ((packedEntry w 0 j.column)^p) := by
    apply gradientBudget_of_packed_checks s.shells p hp (.here : Slot [Data s] _) (.cons w .nil)
      (offKnot s) offset (knot_fits s) fits f hs origin h0 gaps hn
    · exact secant
    · exact (nonnegative_iff_positive_slack _).1 (sub_nonneg.mpr cost)
  exact ⟨fun f h => one 2 le_rfl _ (centre_fits s) .centreGrad f cn h cm,
    fun f h => one 3 (by decide) _ (box_fits s) .boxGrad f bn h bm⟩

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
