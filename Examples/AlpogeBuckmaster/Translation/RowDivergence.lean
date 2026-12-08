import Translation.RowAxis
import Translation.RowDerivatives

namespace AlpogeBuckmaster.Translation.CellRows
open NumericalCertificates CellPolynomials ComplexNode RealNode Breakdown.CertCell Breakdown.CellCert.CellAnalysis
noncomputable section

private def weight (i j : ℕ) : ℂ := (((if (i : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ) : ℂ)
private theorem weight_fin (i j : Fin n) : weight i.val j.val = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [weight,h,sub_eq_zero,show i.val=j.val ↔ i=j from Fin.ext_iff.symm]

private def power (x : ℝ) (k : ℕ) := x ^ (k : ℤ).toNat
private def slopeValue (x w : ℝ) (k : ℕ) := ((k : ℤ) : ℝ) * x ^ ((k : ℤ)-1).toNat * 2 / w
private theorem slopeValue_eq (x w : ℝ) (k : ℕ) : slopeValue x w k = powerSlope x w k := by
  have h : ((k : ℤ)-1).toNat = k-1 := by omega
  simp [slopeValue,powerSlope,h]

private def indicator (i j : ℕ) : ℤ := if (i : ℤ)-j=0 then 1 else 0
private def factor (r u v wr wz : ℝ) (m : ℤ) (c p q : ℕ) : ℂ :=
  ⟨(indicator c 0 : ℝ)*(r*slopeValue u wr p+power u p)*power v q +
      (indicator c 2 : ℝ)*r*power u p*slopeValue v wz q,
    ((indicator c 1*m : ℤ) : ℝ)*power u p*power v q⟩

private def divTensor (a : Tensor (Coeff tests d)) (r u v wr wz : ℝ) (m : ℤ) : Tensor (CVec tests) :=
    let env : Tuple Tensor [Coeff tests d,R0,R0,R0,R0,R0] := .cons a (.cons (fun _ => r) (.cons (fun _ => u)
      (.cons (fun _ => v) (.cons (fun _ => wr) (.cons (fun _ => wz) .nil)))))
    (divergenceStep (.here : Slot [Coeff tests d,R0,R0,R0,R0,R0] _) (.next .here) (.next (.next .here))
      (.next (.next (.next .here))) (.next (.next (.next (.next .here))))
      (.next (.next (.next (.next (.next .here))))) m).eval env

private theorem divergence_eval (a : Tensor (Coeff tests d)) (r u v wr wz : ℝ) (m : ℤ) (i : Fin tests) :
    divTensor a r u v wr wz m (vecCoord i) =
    ∑ c : Fin 3, ∑ p, ∑ q, a (coeffCoord i c p q) * factor r u v wr wz m c p q := by
  change (∑ b : Coord [tests,3,d+1,d+1], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    ∑ _ : Coord [], ∑ _ : Coord [], a b * factor r u v wr wz m (b 1) (b 2) (b 3) * weight i.val (b 0).val) = _
  rw [sumCoefficients]
  change (∑ j : Fin tests, ∑ c : Fin 3, ∑ p, ∑ q, ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    ∑ _ : Coord [], a (coeffCoord j c p q) * factor r u v wr wz m c p q * weight i.val j.val) = _
  simp [Coord,weight_fin,mul_ite,Finset.sum_ite_irrel]

private theorem factor_radial (r u v wr wz : ℝ) (m : ℤ) (p q : ℕ) :
    factor r u v wr wz m 0 p q =
      (((r * powerSlope u wr p + u^p) * v^q : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [factor,indicator,power,slopeValue_eq,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_pow]

private theorem factor_angular (r u v wr wz : ℝ) (m : ℤ) (p q : ℕ) :
    factor r u v wr wz m 1 p q = Complex.I * (m : ℂ) * (u : ℂ)^p * (v : ℂ)^q := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
  apply Complex.ext <;> simp [factor,indicator,power,Complex.mul_re,Complex.mul_im,-Complex.ofReal_pow]

private theorem factor_vertical (r u v wr wz : ℝ) (m : ℤ) (p q : ℕ) :
    factor r u v wr wz m 2 p q = ((r*u^p*powerSlope v wz q : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [factor,indicator,power,slopeValue_eq,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_pow]

private theorem sum_divergence (a : Tensor (Coeff tests d)) (K : CellBox) (x : ℝ × ℝ) (m : ℤ) (i : Fin tests) :
    let P := tablePoly a i
    (∑ c : Fin 3, ∑ p, ∑ q, a (coeffCoord i c p q) *
      factor x.1 (K.refR x.1) (K.refZ x.2) (K.r₂-K.r₁) (K.z₂-K.z₁) m c p q) =
      (x.1 : ℂ)*radialDerivative (P 0) K x + (P 0).eval K x +
      Complex.I*(m : ℂ)*(P 1).eval K x + (x.1 : ℂ)*verticalDerivative (P 2) K x := by
  intro P
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl,
    factor_radial,factor_angular,factor_vertical,P,radialDerivative,verticalDerivative,CellPoly.eval,tablePoly,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Finset.mul_sum,← Finset.sum_add_distrib]
  repeat erw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  repeat erw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

private def reference (lo hi x : ℝ) : ℝ :=
  ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ((2*x-lo-hi)/(hi-lo))
private def width (lo hi : ℝ) : ℝ := ∑ _ : Coord [], ∑ _ : Coord [], (hi-lo)

private def marginVector (v : Tensor (CVec tests)) (ε : ℝ) :=
  (zeroMargin (.here : Slot [CVec tests,R0] _) (.next .here)).eval (.cons v (.cons (fun _ => ε) .nil))

private def physicalDiv (a : Tensor (Coeff tests d)) (K : CellBox) (x : ℝ × ℝ) (m : ℤ) :=
  divTensor a x.1 (reference K.r₁ K.r₂ x.1) (reference K.z₁ K.z₂ x.2)
    (width K.r₁ K.r₂) (width K.z₁ K.z₂) m

set_option maxHeartbeats 1600000 in
private theorem div_output (a : Tensor (Coeff tests d)) (K : CellBox) (ε : ℝ) (x : ℝ × ℝ)
    (v : Tensor (CVec tests)) (m : ℤ) (axis : Bool) :
    ((fieldChecks tests d m axis).eval (fieldInput a K ε x.1 x.2 v)).get
      (.next (.next (.next (.next .here)))) = marginVector (physicalDiv a K x m) ε := by
  dsimp only [fieldChecks,fieldInput,physicalDiv,divTensor,marginVector,reference,width,TensorMap.eval,selectTensors,Tuple.get]
  rfl

private theorem marginVector_eval (v : Tensor (CVec tests)) (ε : ℝ) (i : Fin tests) :
    marginVector v ε (vecCoord i) = ε - ‖v (vecCoord i)‖ := by
  let gate (j : Fin tests) := ((if (i.val : ℤ)-j.val=0 then 1 else 0 : ℤ) : ℝ)
  have hg (j : Fin tests) : gate j = if i=j then 1 else 0 := by
    by_cases h : i=j <;> simp [gate,h,sub_eq_zero,show i.val=j.val ↔ i=j from Fin.ext_iff.symm]
  change (∑ u : Coord [tests], ∑ _ : Coord [], (ε - Real.sqrt ((v u).re^2+(v u).im^2)) * gate (u 0)) = _
  rw [sumVector]
  change (∑ j : Fin tests, ∑ _ : Coord [], (ε - Real.sqrt ((v (vecCoord j)).re^2+(v (vecCoord j)).im^2)) * gate j) = _
  simp [Coord,hg,mul_ite,Complex.norm_def,Complex.normSq_apply,pow_two]

private theorem physicalDiv_eq (a : Tensor (Coeff tests d)) (K : CellBox) (x : ℝ × ℝ) (m : ℤ) (i : Fin tests) :
    let P := tablePoly a i
    physicalDiv a K x m (vecCoord i) =
      (x.1 : ℂ)*radialDerivative (P 0) K x + (P 0).eval K x +
      Complex.I*(m : ℂ)*(P 1).eval K x + (x.1 : ℂ)*verticalDerivative (P 2) K x := by
  intro P
  rw [physicalDiv,divergence_eval,← sum_divergence a K x m i]
  simp [reference,width,Coord,CellBox.refR,CellBox.refZ]

attribute [local irreducible] TensorMap.eval fieldChecks
/-- The solenoidal residual bound at every positive slack forces the exact
cylindrical divergence to vanish at the selected physical point. -/
theorem div_vanishes (a : Tensor (Coeff tests d)) (K : CellBox) (x : ℝ × ℝ) (m : ℤ) (axis : Bool)
    (v : Tensor (CVec tests)) (check : ∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[tests],[tests],[tests]]
      ((fieldChecks tests d m axis).eval (fieldInput a K ε x.1 x.2 v))) (i : Fin tests) :
    let P := tablePoly a i
    (x.1 : ℂ)*deriv (fun r => (P 0).eval K (r,x.2)) x.1 + (P 0).eval K x +
      Complex.I*(m : ℂ)*(P 1).eval K x + (x.1 : ℂ)*deriv (fun z => (P 2).eval K (x.1,z)) x.2 = 0 := by
  intro P
  rw [deriv_radial _ _ x,deriv_vertical _ _ x,← physicalDiv_eq a K x m i]
  let y := physicalDiv a K x m (vecCoord i)
  have selectSlot (xs : Tuple Tensor [R0,R0,R0,R0,Vec tests,Vec tests,Vec tests])
      (h : allPositive [[],[],[],[],[tests],[tests],[tests]] xs) :
      0 < xs.get (.next (.next (.next (.next .here)))) (vecCoord i) := by
    match xs with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))))) => exact h.2.2.2.2.1 _
  have bound (ε : ℝ) (he : 0 < ε) : 0 < -‖y‖+ε := by
    have h := selectSlot ((fieldChecks tests d m axis).eval (fieldInput a K ε x.1 x.2 v)) (check ε he)
    rw [div_output,marginVector_eval] at h
    rwa [sub_eq_add_neg,add_comm] at h
  have h := (nonnegative_iff_positive_slack _).2 bound
  exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))

end
end AlpogeBuckmaster.Translation.CellRows


namespace AlpogeBuckmaster.Translation.RowFamily
open NumericalCertificates CellPolynomials ComplexNode Breakdown.CertCell Breakdown.CellCert.CellAnalysis
noncomputable section

attribute [local irreducible] TensorMap.eval Region.Mem allPositive
theorem tested_divergence (s : Layout n) (w : (certificate s).witness) (a : Fin (Fintype.card (RowIndex s)))
    (p : ℝ × ℝ) :
    let R := decodeRows s w.val
    let box := CellMesh.decodeBox (meshData s w.val)
    (p.1 : ℂ)*deriv (fun r => R.testValue box a 0 (r,p.2)) p.1 + R.testValue box a 0 p +
      Complex.I*(labelAzimuth s.azimuthOrder (R.labelOf a) : ℂ)*R.testValue box a 1 p +
      (p.1 : ℂ)*deriv (fun z => R.testValue box a 2 (p.1,z)) p.2 = 0 := by
  intro R box
  obtain ⟨b,t,hc,hl,ht⟩ := row_representation s w.val a
  let B := block s b
  let K := box B.cell
  have h := CellRows.div_vanishes (blockCoefficients s w.val b) K p (B.label.1 * (s.azimuthOrder : ℤ))
    (s.mesh.cells B.cell).axis (fieldTestVector s b) (fun ε he => block_fields s w b ε p.1 p.2 he) t
  unfold RowValues.testValue
  dsimp only [R]
  simp only [hc,hl,ht,representative_field s w b t]
  exact h

/-- All fifteen clauses of the paper's row hypothesis follow from one DSL witness. -/
theorem isRowValues_of_witness (s : Layout n) (w : (certificate s).witness) :
    Instance.IsRowValues (CellMesh.decodeMesh s.mesh (meshData s w.val)) (decodeRows s w.val)
      s.azimuthOrder (weightCap s w.val) :=
  isRowValues_of_field_checks s w (tested_divergence s w) (tested_axis s w) (tested_gram_posDef s w)

end
end AlpogeBuckmaster.Translation.RowFamily
