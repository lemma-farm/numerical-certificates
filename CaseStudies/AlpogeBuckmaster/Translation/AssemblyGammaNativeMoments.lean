import Certificate.AssemblyGammaNativeMoments
import Translation.AssemblyGammaPolynomials
import Translation.PlaneJoins

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode PlaneJoins
open ComplexNode (CMat)
open Breakdown.CellCert.CellAnalysis
open MvPolynomial
noncomputable section

/-- Decode the two physical monomial axes of each field component and column. -/
def polynomialColumns (c : Tensor (PolyColumns rows cols d)) : Fin rows → Fin cols → Poly :=
  fun s j => physical (fun a b => c (coeffCoord s j a b))

def crossGramInputs (f : Tensor (PolyColumns rows cols d)) (g : Tensor (PolyColumns rows cols e))
    (box : CellBox) : Tuple Tensor [PolyColumns rows cols d,PolyColumns rows cols e,R0,R0,R0,R0] :=
  .cons f (.cons g (.cons (fun _ => box.r₁) (.cons (fun _ => box.r₂)
    (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil)))))

private abbrev Degrees (d : ℕ) := Fin (d+1) × Fin (d+1)

private def intMoment (a b : ℝ) (n : ℤ) : ℝ :=
  (b ^ (n+1).toNat - a ^ (n+1).toNat) / ((n+1 : ℤ) : ℝ)

private theorem intMoment_eq (a b : ℝ) (n : ℕ) :
    intMoment a b (n : ℤ) = EnergyLeaf.powerMoment a b n := by
  unfold intMoment EnergyLeaf.powerMoment
  rw [← Int.natCast_one, ← Int.natCast_add]
  simp

private theorem gate_fin (a b : Fin n) : gate (k := .complex) a.val b.val = if a = b then 1 else 0 := by
  simp only [gate_complex, Fin.ext_iff]

private theorem conj_pair (z : ℂ) : (⟨z.re,-z.im⟩ : ℂ) = starRingEnd ℂ z := by
  apply Complex.ext <;> simp

private theorem finitePair_columns (f : Tensor (PolyColumns rows cols d))
    (g : Tensor (PolyColumns rows cols e)) (box : CellBox) (valid : IsCellBox box)
    (radial : Bool) (s : Fin rows) (i j : Fin cols) :
    finitePair box (if radial then X 0 else 1) (polynomialColumns f s j) (polynomialColumns g s i) =
      ∑ a : Fin (d+1), ∑ b : Fin (d+1), ∑ c : Fin (e+1), ∑ l : Fin (e+1),
        f (coeffCoord s j a b) * starRingEnd ℂ (g (coeffCoord s i c l)) *
          ((EnergyLeaf.powerMoment box.r₁ box.r₂ (a.val+c.val+(if radial then 1 else 0)) *
            EnergyLeaf.powerMoment box.z₁ box.z₂ (b.val+l.val) : ℝ) : ℂ) := by
  let shift : ℕ := if radial then 1 else 0
  let F (u : Degrees d) := f (coeffCoord s j u.1 u.2)
  let G (v : Degrees e) := g (coeffCoord s i v.1 v.2)
  let coeff (uv : Degrees d × Degrees e) := F uv.1 * starRingEnd ℂ (G uv.2)
  let r (uv : Degrees d × Degrees e) := uv.1.1.val + uv.2.1.val + shift
  let z (uv : Degrees d × Degrees e) := uv.1.2.val + uv.2.2.val
  have evalF (p : ℝ × ℝ) :
      atPoint p (polynomialColumns f s j) = ∑ u : Degrees d, F u * (p.1 : ℂ)^u.1.val * (p.2 : ℂ)^u.2.val := by
    rw [Fintype.sum_prod_type]
    exact physical_at _ p
  have evalG (p : ℝ × ℝ) :
      atPoint p (polynomialColumns g s i) = ∑ v : Degrees e, G v * (p.1 : ℂ)^v.1.val * (p.2 : ℂ)^v.2.val := by
    rw [Fintype.sum_prod_type]
    exact physical_at _ p
  have evalWeight (p : ℝ × ℝ) : atPoint p (if radial then X 0 else 1) = (p.1 : ℂ)^shift := by
    cases radial <;> simp [shift, atPoint]
  have expand (p : ℝ × ℝ) :
      atPoint p (if radial then X 0 else 1) * atPoint p (polynomialColumns f s j) *
          starRingEnd ℂ (atPoint p (polynomialColumns g s i)) =
        ∑ uv : Degrees d × Degrees e, coeff uv * (p.1 : ℂ)^r uv * (p.2 : ℂ)^z uv := by
    rw [evalWeight, evalF, evalG,
      Fintype.sum_prod_type (fun uv : Degrees d × Degrees e => coeff uv * (p.1 : ℂ)^r uv * (p.2 : ℂ)^z uv)]
    simp only [map_sum, map_mul, map_pow, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [coeff, r, z, pow_add]
    ring
  rw [finitePair_eq box valid]
  simp_rw [expand]
  rw [EnergyLeaf.integral_rect_monomial_sum valid Finset.univ coeff r z]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- The finite tensor contraction computes the cross Gram matrix of the
decoded polynomial columns. -/
theorem crossGram_eval (f : Tensor (PolyColumns rows cols d)) (g : Tensor (PolyColumns rows cols e))
    (box : CellBox) (valid : IsCellBox box) (radial : Bool) :
    (crossGram rows cols d e radial).eval (crossGramInputs f g box) =
      .cons (fun p => vectorGram box (if radial then X 0 else 1)
        (polynomialColumns f) (polynomialColumns g) (p 0) (p 1)) .nil := by
  let shift : ℤ := if radial then 1 else 0
  let matrix (p : Coord [cols,cols]) : ℂ :=
    ∑ u : Coord [rows,cols,d+1,d+1], ∑ v : Coord [rows,cols,e+1,e+1],
      ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    f u * (⟨(g v).re,-(g v).im⟩ : ℂ) *
      ((intMoment box.r₁ box.r₂ ((u 2).val+(v 2).val+shift) *
        intMoment box.z₁ box.z₂ ((u 3).val+(v 3).val) : ℝ) : ℂ) *
      gate (k := .complex) (p 1).val (u 1).val * gate (k := .complex) (u 0).val (v 0).val *
      gate (k := .complex) (p 0).val (v 1).val
  change (Tuple.cons matrix .nil : Tuple Tensor [CMat cols cols]) = _
  apply congrArg (fun H : Tensor (CMat cols cols) => Tuple.cons H .nil)
  funext p
  unfold matrix
  let i : Fin cols := p 0
  let j : Fin cols := p 1
  have sumScalar (a : ℂ) : (∑ _ : Coord [], a) = a := by simp [Coord]
  simp_rw [sumScalar, sum_coeffs]
  change (∑ s : Fin rows, ∑ j' : Fin cols, ∑ a : Fin (d+1), ∑ b : Fin (d+1),
      ∑ t : Fin rows, ∑ i' : Fin cols, ∑ c : Fin (e+1), ∑ l : Fin (e+1),
    f (coeffCoord s j' a b) * (⟨(g (coeffCoord t i' c l)).re,-(g (coeffCoord t i' c l)).im⟩ : ℂ) *
      ((intMoment box.r₁ box.r₂ ((a.val : ℤ)+c.val+shift) *
        intMoment box.z₁ box.z₂ ((b.val : ℤ)+l.val) : ℝ) : ℂ) *
      gate (k := .complex) j.val j'.val * gate (k := .complex) s.val t.val *
      gate (k := .complex) i.val i'.val) =
    vectorGram box (if radial then X 0 else 1) (polynomialColumns f) (polynomialColumns g) i j
  have shift_cast : shift = ((if radial then 1 else 0 : ℕ) : ℤ) := by cases radial <;> rfl
  rw [vectorGram, Matrix.sum_apply]
  simp only [gate_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, conj_pair, shift_cast,
    ← Int.natCast_add, intMoment_eq, finiteGram, finitePair_columns _ _ _ valid]

def normalMomentInputs (f : Tensor (PolyColumns rows cols d)) (box : CellBox) :
    Tuple Tensor [PolyColumns rows cols d,R0,R0,R0,R0] :=
  .cons f (.cons (fun _ => box.r₁) (.cons (fun _ => box.r₂)
    (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil))))

private theorem finitePair_monomial (f : Tensor (PolyColumns rows cols d))
    (box : CellBox) (valid : IsCellBox box) (radial : Bool) (s : Fin rows) (k : Fin cols)
    (i j : Fin (e+1)) :
    finitePair box (if radial then X 0 else 1) (polynomialColumns f s k) (monomial i.val j.val) =
      ∑ a : Fin (d+1), ∑ b : Fin (d+1), f (coeffCoord s k a b) *
        ((EnergyLeaf.powerMoment box.r₁ box.r₂ (a.val+i.val+(if radial then 1 else 0)) *
          EnergyLeaf.powerMoment box.z₁ box.z₂ (b.val+j.val) : ℝ) : ℂ) := by
  let g : Tensor (PolyColumns rows cols e) := fun u =>
    if (u 2).val = i.val then if (u 3).val = j.val then 1 else 0 else 0
  have coeff (a b : Fin (e+1)) :
      g (coeffCoord s k a b) = if a = i then if b = j then 1 else 0 else 0 := by
    change (if a.val = i.val then if b.val = j.val then (1 : ℂ) else 0 else 0) = _
    simp only [← Fin.ext_iff]
  have decoded : polynomialColumns g s k = monomial i.val j.val := by
    simp only [polynomialColumns, physical, coeff, apply_ite C, C_1, C_0, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have conjugated (a b : Fin (e+1)) :
      starRingEnd ℂ (g (coeffCoord s k a b)) = if a = i then if b = j then 1 else 0 else 0 := by
    simp only [coeff, apply_ite (starRingEnd ℂ), map_zero, map_one]
  rw [← decoded, finitePair_columns f g box valid]
  simp only [conjugated, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The normal equation entries are the weighted pairings against each
test monomial. -/
theorem normalMoments_eval (f : Tensor (PolyColumns rows cols d))
    (box : CellBox) (valid : IsCellBox box) (radial : Bool) (e : ℕ) :
    (normalMoments rows cols d e radial).eval (normalMomentInputs f box) =
      .cons (fun p => finitePair box (if radial then X 0 else 1)
        (polynomialColumns f (p 0) (p 1)) (monomial (p 2).val (p 3).val)) .nil := by
  let shift : ℤ := if radial then 1 else 0
  let moments (p : Coord [rows,cols,e+1,e+1]) : ℂ :=
    ∑ u : Coord [rows,cols,d+1,d+1],
      ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    f u * ((intMoment box.r₁ box.r₂ ((u 2).val+(p 2).val+shift) *
      intMoment box.z₁ box.z₂ ((u 3).val+(p 3).val) : ℝ) : ℂ) *
      gate (k := .complex) (p 0).val (u 0).val * gate (k := .complex) (p 1).val (u 1).val
  change (Tuple.cons moments .nil : Tuple Tensor [PolyColumns rows cols e]) = _
  apply congrArg (fun H : Tensor (PolyColumns rows cols e) => Tuple.cons H .nil)
  funext p
  let s : Fin rows := p 0
  let k : Fin cols := p 1
  let i : Fin (e+1) := p 2
  let j : Fin (e+1) := p 3
  have sumScalar (a : ℂ) : (∑ _ : Coord [], a) = a := by simp [Coord]
  simp_rw [moments, sumScalar, sum_coeffs]
  change (∑ s' : Fin rows, ∑ k' : Fin cols, ∑ a : Fin (d+1), ∑ b : Fin (d+1),
    f (coeffCoord s' k' a b) *
      ((intMoment box.r₁ box.r₂ ((a.val : ℤ)+i.val+shift) *
        intMoment box.z₁ box.z₂ ((b.val : ℤ)+j.val) : ℝ) : ℂ) *
      gate (k := .complex) s.val s'.val * gate (k := .complex) k.val k'.val) =
    finitePair box (if radial then X 0 else 1) (polynomialColumns f s k) (monomial i.val j.val)
  have shift_cast : shift = ((if radial then 1 else 0 : ℕ) : ℤ) := by cases radial <;> rfl
  rw [finitePair_monomial f box valid radial s k i j]
  simp only [gate_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, shift_cast, ← Int.natCast_add, intMoment_eq]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
