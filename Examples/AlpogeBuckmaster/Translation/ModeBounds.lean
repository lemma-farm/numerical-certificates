import Certificate.ModeBounds
import NumericalCertificates.Auxiliary
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.ModeBounds

open NumericalCertificates Breakdown.CertCell.TailBand Breakdown.CellCert.CellAnalysis
noncomputable section

private def constant (x : ℝ) : Tensor R0 := fun _ => x

private def positivePart (x : ℝ) := (x + Real.sqrt (x ^ 2)) / 2

private theorem positivePart_eq (x : ℝ) : positivePart x = max x 0 := by
  rw [positivePart, Real.sqrt_sq_eq_abs]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx]
    ring
  · rw [abs_of_nonpos hx, max_eq_right hx]
    ring

private theorem sub_max_eq_min (x : ℝ) : x - max x 0 = min x 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, min_eq_right hx, sub_self]
  · rw [max_eq_right hx, min_eq_left hx, sub_zero]

private theorem forall_coord_scalar (P : Prop) : (∀ _ : Coord [], P) ↔ P :=
  ⟨fun h => h (fun i => Fin.elim0 i), fun h _ => h⟩

/-- The six coefficients of one paper test, in the order used by the DSL. -/
def pointArgs (a : PointCoef) (k r shift ε : ℝ) :
    Tuple Tensor [R0, R0, R0, R0, R0, R0, R0, R0, R0, R0] :=
  .cons (constant a.hess) (.cons (constant a.curlGrad) (.cons (constant a.curl)
    (.cons (constant a.grad) (.cons (constant a.vel) (.cons (constant a.cross)
    (.cons (constant k) (.cons (constant r) (.cons (constant shift) (.cons (constant ε) .nil)))))))))

theorem pointTest_eval (a : PointCoef) (k r shift ε : ℝ) :
    (pointTest.eval (pointArgs a k r shift ε)) =
      .cons (constant (ε + a.hess)) (.cons (constant (ε + shift))
        (.cons (constant (ε + (a.gradFloor k r - shift))) (.cons (constant (ε + a.velWithShift k r shift))
        (.cons (constant (ε + (4 * (a.gradFloor k r - shift) * a.velWithShift k r shift - a.cross ^ 2))) .nil)))) := by
  let g (s : ℝ) := ∑ _ : Coord [], ∑ _ : Coord [], (positivePart (k - s)) ^ 2 / r ^ 2
  let c := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (a.curl + a.curlGrad * g 1)
  let f₁ := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (a.grad + 2 * (c - positivePart c) + a.hess * g 2 - shift)
  let f₀ := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (a.vel + shift * g 1)
  change Tuple.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], (ε + a.hess)))
    (.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], (ε + shift)))
      (.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], (ε + f₁)))
        (.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], (ε + f₀)))
          (.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
            (ε + (4 * f₁ * f₀ - a.cross ^ 2)))) .nil)))) = _
  simp [Coord, g, c, f₁, f₀, sub_max_eq_min, positivePart_eq,
    PointCoef.gradFloor, PointCoef.curlWithGain, PointCoef.velWithShift, mul_div_assoc]

/-- Testing the same point and coefficients at every positive slack recovers
all five weak comparisons in Appendix B.29. -/
theorem pointTest_iff (a : PointCoef) (k r shift : ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[], [], [], [], []] (pointTest.eval (pointArgs a k r shift ε))) ↔
      a.PassesTest k r shift := by
  simp only [pointTest_eval, allPositive, constant, forall_coord_scalar, and_true, PointCoef.PassesTest]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, sub_nonneg.mp ?_⟩ <;>
      apply (nonnegative_iff_positive_slack _).2 <;>
      intro ε hε
    · simpa only [add_comm] using (h ε hε).1
    · simpa only [add_comm] using (h ε hε).2.1
    · simpa only [add_comm] using (h ε hε).2.2.1
    · simpa only [add_comm] using (h ε hε).2.2.2.1
    · simpa only [add_comm] using (h ε hε).2.2.2.2
  · rintro ⟨hh, hs, hg, hv, hd⟩ ε hε
    exact ⟨add_pos_of_pos_of_nonneg hε hh, add_pos_of_pos_of_nonneg hε hs,
      add_pos_of_pos_of_nonneg hε hg, add_pos_of_pos_of_nonneg hε hv,
      add_pos_of_pos_of_nonneg hε (sub_nonneg.mpr hd)⟩

/-- Use the given point of the charge fields for all eight stretch inputs. -/
def stretchArgs (a : PointCoef) (ec : EntryCharges) (p : ℝ × ℝ) :
    Tuple Tensor [R0, R0, R0, R0, R0, R0, R0, R0, R0, R0, R0, R0, R0, R0] :=
  .cons (constant a.hess) (.cons (constant a.curlGrad) (.cons (constant a.curl)
    (.cons (constant a.grad) (.cons (constant a.vel) (.cons (constant a.cross)
    (.cons (constant ec.stretchConst) (.cons (constant (ec.strain p))
    (.cons (constant (ec.meanGrad p)) (.cons (constant (ec.waveGrad p))
    (.cons (constant (ec.length p)) (.cons (constant (ec.curlCharge p))
    (.cons (constant (ec.gradCharge p)) (.cons (constant (ec.velCharge p)) .nil)))))))))))))

theorem withStretch_eval (a : PointCoef) (ec : EntryCharges) (p : ℝ × ℝ) :
    let b := a.charged ec p
    withStretch.eval (stretchArgs a ec p) =
      .cons (constant b.hess) (.cons (constant b.curlGrad) (.cons (constant b.curl)
        (.cons (constant b.grad) (.cons (constant b.vel) (.cons (constant b.cross) .nil))))) := by
  intro b
  change Tuple.cons (constant a.hess) (.cons (constant a.curlGrad)
    (.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (a.curl - ec.strain p - ec.curlCharge p)))
    (.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (a.grad - ec.stretchConst / 2 * ec.waveGrad p * ec.length p - ec.gradCharge p)))
    (.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (a.vel - ec.stretchConst / 2 * ec.waveGrad p / ec.length p - ec.velCharge p)))
    (.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (a.cross + ec.stretchConst * ec.meanGrad p))) .nil))))) = _
  simp [Coord, b, PointCoef.charged, PointCoef.withStretch]

private def leastEigenValue (axis : Bool) (j : ℝ) (K : CellBox) : ℝ :=
  let radial := j * (j + (if axis then 2 else 1)) * (2 / (K.r₂ - K.r₁)) ^ 2
  let height := j * (j + 1) * (2 / (K.z₂ - K.z₁)) ^ 2
  height + ((radial - height) - positivePart (radial - height))

private theorem add_min_sub (x y : ℝ) : y + min (x - y) 0 = min x y := by
  rw [add_min]
  congr 1 <;> ring

private theorem leastEigenValue_eq (axis : Bool) (K : CellBox) (j : ℕ)
    (ha : axis = true ↔ K.IsAxis) :
    leastEigenValue axis j K = min (radialEigen K j) (heightEigen K j) := by
  have haxis : axis = true ↔ K.r₁ = 0 := ha
  simp only [leastEigenValue, positivePart_eq, sub_max_eq_min, add_min_sub, radialEigen,
    heightEigen, ← haxis]
  cases axis <;> rfl

/-- Use all four physical cell endpoints and the azimuth for the tail gains. -/
def tailGainsArgs (K : CellBox) (k ε : ℝ) : Tuple Tensor [R0, R0, R0, R0, R0, R0] :=
  .cons (constant K.r₁) (.cons (constant K.r₂) (.cons (constant K.z₁)
    (.cons (constant K.z₂) (.cons (constant k) (.cons (constant ε) .nil)))))

theorem tailGains_eval (axis : Bool) (Q : ℕ) (K : CellBox) (k ε : ℝ)
    (ha : axis = true ↔ K.IsAxis) :
    (tailGains axis Q).eval (tailGainsArgs K k ε) =
      .cons (constant (hessTailGain K Q k)) (.cons (constant (curlTailGain K Q k))
        (.cons (constant (velTailGain K Q)) (.cons (constant (if axis then ε - |K.r₁| else K.r₁)) .nil))) := by
  let base := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (if axis then 1 else K.r₁) * leastEigenValue axis ((Int.ofNat (Q+1)) : ℝ) K
  let outputs : Tuple Tensor [R0, R0, R0, R0] := .cons
    (constant (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (base + positivePart (k-2)^2 / K.r₂)))
    (.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (base + positivePart (k-1)^2 / K.r₂)))
      (.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
        leastEigenValue axis ((Int.ofNat Q) : ℝ) K))
      (.cons (constant (∑ _ : Coord [], ∑ _ : Coord [],
        if axis then ε - Real.sqrt (K.r₁ ^ 2) else K.r₁)) .nil)))
  have evaluated : (tailGains axis Q).eval (tailGainsArgs K k ε) = outputs := by
    cases axis <;> rfl
  rw [evaluated]
  have haxis : axis = true ↔ K.r₁ = 0 := ha
  have nextEigen : leastEigenValue axis ((Q : ℝ) + 1) K =
      min (radialEigen K (Q + 1)) (heightEigen K (Q + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using leastEigenValue_eq axis K (Q + 1) ha
  simp [Coord, outputs, base, leastEigenValue_eq axis K _ ha, nextEigen, Int.cast_natCast,
    positivePart_eq, hessTailGain, curlTailGain, velTailGain, tailGain, CellBox.innerRadius,
    ← haxis, Real.sqrt_sq_eq_abs]

/-- The last output ties the axis tag to the geometric test (K.r₁=0).
An off-axis tag additionally certifies the strict lower-radius sign. -/
theorem axis_of_tailGains (axis : Bool) (Q : ℕ) (K : CellBox) (k : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ o : Coord [],
      0 < (((tailGains axis Q).eval (tailGainsArgs K k ε)).get (.next (.next (.next .here))) o)) :
    (axis = true ↔ K.IsAxis) ∧ 0 ≤ K.r₁ := by
  have tag (ε : ℝ) (hε : 0 < ε) :
      0 < (if axis then ε - |K.r₁| else K.r₁) := by
    have ho := h ε hε (fun i => Fin.elim0 i)
    let value := if axis then ε - Real.sqrt (K.r₁ ^ 2) else K.r₁
    let residual := ∑ _ : Coord [], ∑ _ : Coord [], value
    have evaluated (o : Coord []) :
        ((tailGains axis Q).eval (tailGainsArgs K k ε)).get (.next (.next (.next .here))) o =
          residual := by
      cases axis <;> rfl
    rw [evaluated] at ho
    simpa [residual, value, Coord, Real.sqrt_sq_eq_abs] using ho
  cases axis
  · have hp : 0 < K.r₁ := tag 1 zero_lt_one
    exact ⟨by simp [CellBox.IsAxis, hp.ne'], hp.le⟩
  · have hs : 0 ≤ -|K.r₁| := (nonnegative_iff_positive_slack _).2 fun ε hε => by
      simpa [sub_eq_add_neg, add_comm] using tag ε hε
    have hz : K.r₁ = 0 := abs_eq_zero.mp (le_antisymm (neg_nonneg.mp hs) (abs_nonneg _))
    exact ⟨by simp [CellBox.IsAxis, hz], hz.ge⟩

/-- The ten budget entries followed by the matching hessian, curl and velocity gains. -/
def tailBudgetArgs (b : TailBudget) (hg cg vg ε : ℝ) :
    Tuple Tensor [R0, R0, R0, R0, R0, R0, R0, R0, R0, R0, R0, R0, R0, R0] :=
  .cons (constant b.hessFloor) (.cons (constant b.curlGradFloor) (.cons (constant b.curlAbsorb)
    (.cons (constant b.gradAbsorb) (.cons (constant b.velAbsorb) (.cons (constant b.gradPotential)
    (.cons (constant b.velPotential) (.cons (constant b.gradLeak) (.cons (constant b.velLeak)
    (.cons (constant b.globalLeak) (.cons (constant hg) (.cons (constant cg)
    (.cons (constant vg) (.cons (constant ε) .nil)))))))))))))

theorem tailBudget_eval (b : TailBudget) (K : CellBox) (Q : ℕ) (k ε : ℝ) :
    tailBudget.eval (tailBudgetArgs b (hessTailGain K Q k) (curlTailGain K Q k) (velTailGain K Q) ε) =
      .cons (constant (b.hessFloor * hessTailGain K Q k -
        (b.gradCharge K Q k + b.gradPotential + b.gradLeak + b.globalLeak + b.velCharge / velTailGain K Q) + ε))
        .nil := by
  let v := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    positivePart (b.velAbsorb + b.velPotential + b.velLeak)
  let g := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (b.gradAbsorb + 2 * positivePart (b.curlAbsorb - b.curlGradFloor * curlTailGain K Q k))
  change Tuple.cons (constant (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (b.hessFloor * hessTailGain K Q k -
      (g + b.gradPotential + b.gradLeak + b.globalLeak + v / velTailGain K Q) + ε))) .nil = _
  simp [Coord, v, g, positivePart_eq, TailBudget.velCharge, TailBudget.gradCharge]

/-- The budget test uses the three gain outputs at the same cell, degree and mode. -/
theorem tailBudget_iff (b : TailBudget) (K : CellBox) (Q : ℕ) (k : ℝ) (axis : Bool)
    (ha : axis = true ↔ K.IsAxis) :
    (∀ ε : ℝ, 0 < ε →
      let gains := (tailGains axis Q).eval (tailGainsArgs K k ε)
      let o : Coord [] := fun i => Fin.elim0 i
      allPositive [[]] (tailBudget.eval (tailBudgetArgs b (gains.get .here o)
        (gains.get (.next .here) o) (gains.get (.next (.next .here)) o) ε))) ↔ b.Holds K Q k := by
  simp only [tailGains_eval axis Q K k _ ha, Tuple.get, constant, tailBudget_eval, allPositive,
    forall_coord_scalar, and_true, TailBudget.Holds]
  rw [← nonnegative_iff_positive_slack, sub_nonneg]

end
end AlpogeBuckmaster.Translation.ModeBounds
