import Translation.RowGram
import Certificate.CellRows

namespace AlpogeBuckmaster.Translation.CellRows
open NumericalCertificates CellPolynomials RealNode ComplexNode Breakdown.CertCell Breakdown.CellCert.CellAnalysis
noncomputable section

private def eqWeight (x y : ℕ) : ℂ := (((if (x : ℤ) - y = 0 then 1 else 0 : ℤ) : ℝ) : ℂ)
private theorem eqWeight_fin (x y : Fin n) : eqWeight x.val y.val = if x = y then 1 else 0 := by
  by_cases h : x=y <;> simp [eqWeight,h,sub_eq_zero,show x.val=y.val ↔ x=y from Fin.ext_iff.symm]

theorem axisTraces_eval (a : Slot Γ (Coeff tests d)) (v : Slot Γ R0) (env : Tuple Tensor Γ)
    (z : ℝ) (hv : ∀ o, env.get v o = z) (i : Fin tests) (c : Fin 2) :
    (axisTraces a v).eval env (pairCoord i c) =
      ∑ p, ∑ q, env.get a (coeffCoord i (c.castLE (by decide : 2 ≤ 3)) p q) * (-1 : ℂ)^p.val * (z : ℂ)^q.val := by
  let k : Fin 3 := c.castLE (by decide)
  change (∑ u : Coord [tests,3,d+1,d+1], ∑ o : Coord [],
    env.get a u * (((-1 : ℝ)^((u 2).val : ℤ).toNat * (env.get v o)^((u 3).val : ℤ).toNat : ℝ) : ℂ) *
      eqWeight i.val (u 0).val * eqWeight k.val (u 1).val) = _
  simp_rw [hv]
  simp only [Int.toNat_natCast]
  rw [sumCoefficients]
  change (∑ j : Fin tests, ∑ h : Fin 3, ∑ p, ∑ q, ∑ _ : Coord [],
    env.get a (coeffCoord j h p q) * (((-1 : ℝ)^p.val * z^q.val : ℝ) : ℂ) *
      eqWeight i.val j.val * eqWeight k.val h.val) = _
  simp [Coord,eqWeight_fin,mul_ite,Finset.sum_ite_irrel,mul_assoc]
  rfl

/-- At the physical axis the two entries computed by the trace step equal the
radial and angular components evaluated in the authors' coordinates. -/
theorem axisTraces_paper (a : Slot Γ (Coeff tests d)) (v : Slot Γ R0) (env : Tuple Tensor Γ)
    (K : CellBox) (valid : IsCellBox K) (axis : K.IsAxis) (z : ℝ)
    (hv : ∀ o, env.get v o = K.refZ z) (i : Fin tests) (c : Fin 2) :
    (axisTraces a v).eval env (pairCoord i c) =
      (tablePoly (env.get a) i (c.castLE (by decide : 2 ≤ 3))).eval K (0,z) := by
  have lo : K.r₁ = 0 := axis
  have hi : K.r₂ ≠ 0 := (lo ▸ valid.r_order.2).ne'
  have ref : K.refR 0 = -1 := by simp [CellBox.refR,lo,hi]
  rw [axisTraces_eval a v env _ hv]
  simp [tablePoly,CellPoly.eval,ref]
  rfl

private def select (i j : ℕ) : ℝ := ((if (i : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ)
private theorem select_fin (i j : Fin n) : select i.val j.val = if i = j then 1 else 0 := by
  by_cases h : i=j <;> simp [select,h,sub_eq_zero,show i.val = j.val ↔ i=j from Fin.ext_iff.symm]

theorem axisMargin_eval (traces : Slot Γ (CMat tests 2)) (ε : Slot Γ R0) (env : Tuple Tensor Γ)
    (c : Fin 2) (i : Fin tests) (e : ℝ) (he : ∀ o, env.get ε o = e) :
    (axisMargin traces ε true c).eval env (vecCoord i) = e - ‖env.get traces (pairCoord i c)‖ := by
  change (∑ u : Coord [tests,2], ∑ o : Coord [], select (u 1).val c.val *
    (env.get ε o - Real.sqrt ((env.get traces u).re^2+(env.get traces u).im^2)) * select i.val (u 0).val) = _
  rw [sumMatrix]
  change (∑ j : Fin tests, ∑ k : Fin 2, ∑ o : Coord [], select k.val c.val *
    (env.get ε o - Real.sqrt ((env.get traces (pairCoord j k)).re^2 + (env.get traces (pairCoord j k)).im^2)) *
    select i.val j.val) = _
  simp [Coord,he,select_fin,mul_ite,ite_mul,Finset.sum_ite_irrel,Complex.norm_def,Complex.normSq_apply,pow_two]

end
end AlpogeBuckmaster.Translation.CellRows
