import Auxiliary.EnergyLeafLowSlots
import Translation.EnergyLeafMoments

namespace AlpogeBuckmaster.Translation.EnergyLeaf
open NumericalCertificates MeasureTheory Breakdown.CertCell Breakdown.CertCell.CellCalculus
  Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula Breakdown.CellCert.CellEnergy

noncomputable section

/-- The finite local matrix field uses physical radial and height monomials. -/
def decodeLocalCoefficients (field : Tensor (LocalCoefficients dr dz))
    (x : ℝ × ℝ) : Matrix (Fin 12) (Fin 12) ℂ :=
  fun i i' => ∑ p : Fin (dr+1), ∑ s : Fin (dz+1),
    field (localCoeffCoord i i' p s) * (x.1 : ℂ)^p.val * (x.2 : ℂ)^s.val

def slotBasisTable (q : ℕ) (c : ℕ → ℕ → ℝ) : Tensor (BasisCoefficients q) :=
  fun u => if (u 1).val ≤ (u 0).val then c (u 0).val (u 1).val else 0

private def axisValue (c : Tensor (BasisCoefficients q)) (j : Fin (q+1)) (x : ℝ) : ℝ :=
  ∑ u : Fin (q+1), c (pairCoord j u) * x ^ u.val

private theorem axisValue_basisTable (q : ℕ) (c : ℕ → ℕ → ℝ) (j : Fin (q+1)) (x : ℝ) :
    axisValue (slotBasisTable q c) j x =
      ∑ i ∈ Finset.range (j.val+1), c j.val i * x^i := by
  simp only [axisValue, slotBasisTable]
  change (∑ i : Fin (q+1), (if i.val ≤ j.val then c j.val i.val else 0) * x^i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (if i ≤ j.val then c j.val i else 0) * x^i)]
  refine (Finset.sum_subset (Finset.range_mono (by omega : j.val+1 ≤ q+1))
    (fun i _ hi => by simp [show ¬ i ≤ j.val by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi])).symm.trans ?_
  exact Finset.sum_congr rfl fun i hi => by
    simp [(Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

private def strainComponent (a b : Fin 3) : Fin 12 := ⟨3*a.val+b.val, by omega⟩
private def velocityComponent (a : Fin 3) : Fin 12 := ⟨9+a.val, by omega⟩

private def slotComponent {q : ℕ} : LowSlot q → Fin 12
  | .strain a b _ _ => strainComponent a b
  | .velocity a _ _ => velocityComponent a

private def slotRadial {q : ℕ} : LowSlot q → Fin (q+1)
  | .strain _ _ j _ => j
  | .velocity _ j _ => j.castSucc

private def slotHeight {q : ℕ} : LowSlot q → Fin (q+1)
  | .strain _ _ _ l => l
  | .velocity _ _ l => l.castSucc

private theorem slotPairVec {q : ℕ} (B : CellBases) (a : LowSlot q) (x : ℝ × ℝ) (i : Fin 12) :
    pairVec (slotValue B a x).1 (slotValue B a x).2 i =
      if i = slotComponent a then (basisFn B (slotRadial a) (slotHeight a) x : ℂ) else 0 := by
  cases a with
  | strain a b j l =>
      by_cases hi : i.val < 9
      · have he :
            (⟨i.val / 3, by omega⟩ : Fin 3) = a ∧ (⟨i.val % 3, by omega⟩ : Fin 3) = b ↔
            i = strainComponent a b := by
          simp only [Fin.ext_iff, strainComponent]
          omega
        simp [pairVec, slotValue, slotComponent, slotRadial, slotHeight, hi, he]; split_ifs <;> simp_all
      · have he : i ≠ strainComponent a b := by
          simp only [ne_eq, Fin.ext_iff, strainComponent]
          omega
        simp [pairVec, slotValue, slotComponent, hi, he]
  | velocity a j l =>
      by_cases hi : i.val < 9
      · have he : i ≠ velocityComponent a := by
          simp only [ne_eq, Fin.ext_iff, velocityComponent]
          omega
        simp [pairVec, slotValue, slotComponent, hi, he]
      · have he : (⟨i.val-9, by omega⟩ : Fin 3) = a ↔ i = velocityComponent a := by
          simp only [Fin.ext_iff, velocityComponent]
          omega
        simp [pairVec, slotValue, slotComponent, slotRadial, slotHeight, hi, he]; split_ifs <;> simp_all

private theorem matrixSesq_slot {q : ℕ} (B : CellBases) (a b : LowSlot q)
    (A : Matrix (Fin 12) (Fin 12) ℂ) (x : ℝ × ℝ) :
    matrixSesq A (pairVec (slotValue B a x).1 (slotValue B a x).2)
      (pairVec (slotValue B b x).1 (slotValue B b x).2) =
    (basisFn B (slotRadial a) (slotHeight a) x : ℂ) * A (slotComponent a) (slotComponent b) *
      (basisFn B (slotRadial b) (slotHeight b) x : ℂ) := by
  simp [matrixSesq, slotPairVec, apply_ite, ite_mul]

/-- The factor in the paper integral simplifies to the cylindrical Jacobian,
including the radius-zero endpoint on an axis cell. -/
private theorem lineWeight_rHat (K : CellBox) (x : ℝ × ℝ) :
    K.lineWeight x.1 * CellScalars.rHat K x = x.1 := by
  by_cases ha : K.r₁ = 0
  · by_cases hx : x.1 = 0 <;> simp [CellScalars.rHat, CellBox.lineWeight, ha, hx]
  · simp [CellScalars.rHat, CellBox.lineWeight, ha]

private def axisFactor (c : Tensor (BasisCoefficients q)) (j k : Fin (q+1))
    (n : ℕ) (x : ℝ) : ℝ :=
  axisValue c j x * axisValue c k x * x^n

@[local fun_prop] private theorem axisFactor_continuous (c : Tensor (BasisCoefficients q))
    (j k : Fin (q+1)) (n : ℕ) : Continuous (axisFactor c j k n) := by
  unfold axisFactor axisValue
  fun_prop

private theorem axisPairing_integral (c : Tensor (BasisCoefficients q))
    {a b : ℝ} (hab : a ≤ b) (shift : ℕ) (j k : Fin (q+1)) (p : Fin (d+1)) :
    (∫ x in Set.Icc a b, axisFactor c j k (p.val+shift) x) =
      axisPairing c a b shift j k p := by
  let g (s t : Fin (q+1)) (x : ℝ) :=
    c (pairCoord j s) * c (pairCoord k t) * x^(s.val+t.val+p.val+shift)
  have cont (s t) : Continuous (g s t) := by dsimp [g]; fun_prop
  have expand (x : ℝ) : axisFactor c j k (p.val+shift) x = ∑ s, ∑ t, g s t x := by
    simp only [axisFactor, axisValue, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul, g, pow_add]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp_rw [expand]
  rw [integral_finsetSum _ (fun s _ =>
    (continuous_finsetSum _ fun t _ => cont s t).continuousOn.integrableOn_compact isCompact_Icc)]
  unfold axisPairing
  apply Finset.sum_congr rfl
  intro s _
  rw [integral_finsetSum _ (fun t _ => (cont s t).continuousOn.integrableOn_compact isCompact_Icc)]
  exact Finset.sum_congr rfl fun t _ => by
    rw [show g s t = fun x => _ from rfl, integral_const_mul, integral_Icc_pow hab]
    rfl

private theorem localEntry_integral (K : CellBox) (hK : IsCellBox K)
    (field : Tensor (LocalCoefficients dr dz)) (r z : Tensor (BasisCoefficients q))
    (i i' : Fin 12) (j l j' l' : Fin (q+1)) :
    (∫ x in K.rect, (x.1 : ℂ) *
      ((axisValue r j x.1 * axisValue z l x.2 : ℝ) : ℂ) * decodeLocalCoefficients field x i i' *
      ((axisValue r j' x.1 * axisValue z l' x.2 : ℝ) : ℂ)) =
    ∑ p : Fin (dr+1), ∑ s : Fin (dz+1), field (localCoeffCoord i i' p s) *
      ((axisPairing r K.r₁ K.r₂ 1 j j' p * axisPairing z K.z₁ K.z₂ 0 l l' s : ℝ) : ℂ) := by
  let g (p : Fin (dr+1)) (s : Fin (dz+1)) (x : ℝ × ℝ) :=
    field (localCoeffCoord i i' p s) *
      ((axisFactor r j j' (p.val+1) x.1 * axisFactor z l l' (s.val+0) x.2 : ℝ) : ℂ)
  have cont (p s) : Continuous (g p s) := by dsimp [g]; fun_prop
  have expand (x : ℝ × ℝ) :
      (x.1 : ℂ) * ((axisValue r j x.1 * axisValue z l x.2 : ℝ) : ℂ) *
        decodeLocalCoefficients field x i i' *
        ((axisValue r j' x.1 * axisValue z l' x.2 : ℝ) : ℂ) = ∑ p, ∑ s, g p s x := by
    simp only [decodeLocalCoefficients, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro s _
    simp only [g, axisFactor, pow_succ, Nat.add_zero, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [expand]
  let compact : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  rw [integral_finsetSum _ (fun p _ =>
    (continuous_finsetSum _ fun s _ => cont p s).continuousOn.integrableOn_compact compact)]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_finsetSum _ (fun s _ => (cont p s).continuousOn.integrableOn_compact compact)]
  exact Finset.sum_congr rfl fun s _ => by
    dsimp only [g]
    rw [integral_const_mul, integral_complex_ofReal, CellBox.rect, Measure.volume_eq_prod,
      setIntegral_prod_mul (axisFactor r j j' (p.val+1)) (axisFactor z l l' (s.val+0)),
      axisPairing_integral r hK.r_order.2.le, axisPairing_integral z hK.z_order.2.le]

/-- The finite low-slot contribution on the paper's datum ordering. -/
def finiteLowSlotFormWithBases (L : CellLayout) (field : Tensor (LocalCoefficients dr dz))
    (rad height : Tensor (BasisCoefficients L.degCoef)) : Matrix L.Datum L.Datum ℂ :=
  let gram := ((localSlotGram L.degCoef dr dz).eval
    (slotGramArgs field rad height L.box.r₁ L.box.r₂ L.box.z₁ L.box.z₂)).get .here
  formOfRows (slotRow (layoutIndex L)) (fun a b =>
    if a.1 = b.1 then gram (slotGramCoord (slotComponent a.2) (slotRadial a.2) (slotHeight a.2)
      (slotComponent b.2) (slotRadial b.2) (slotHeight b.2)) else 0)

def finiteLowSlotForm (L : CellLayout) (field : Tensor (LocalCoefficients dr dz)) :
    Matrix L.Datum L.Datum ℂ :=
  finiteLowSlotFormWithBases L field (slotBasisTable L.degCoef L.bases.radialCoef)
    (slotBasisTable L.degCoef L.bases.heightCoef)

/-- Recover the paper's low-slot form when the local matrix field agrees with
the finite polynomial encoding on this cell. -/
theorem finiteLowSlotForm_eq (L : CellLayout) (hK : IsCellBox L.box)
    (field : Tensor (LocalCoefficients dr dz)) (A : ℝ × ℝ → Matrix (Fin 12) (Fin 12) ℂ)
    (hA : ∀ x ∈ L.box.rect, A x = decodeLocalCoefficients field x) :
    finiteLowSlotForm L field = lowSlotForm L A := by
  unfold finiteLowSlotForm finiteLowSlotFormWithBases lowSlotForm
  apply congrArg (formOfRows (slotRow (layoutIndex L)))
  funext a b
  split
  · rw [localSlotGram_eval, ← localEntry_integral _ hK]
    apply setIntegral_congr_fun (isClosed_Icc.prod isClosed_Icc).measurableSet
    intro x hx
    dsimp only
    rw [lineWeight_rHat L.box x, matrixSesq_slot, hA x hx]
    simp only [axisValue_basisTable, basisFn, CellBases.radialPoly, CellBases.heightPoly,
      mul_assoc]
  · rfl

theorem finiteLowSlotFormWithBases_eq (L : CellLayout) (hK : IsCellBox L.box)
    (field : Tensor (LocalCoefficients dr dz)) (A : ℝ × ℝ → Matrix (Fin 12) (Fin 12) ℂ)
    (rad height : Tensor (BasisCoefficients L.degCoef))
    (hRad : rad = slotBasisTable L.degCoef L.bases.radialCoef)
    (hHeight : height = slotBasisTable L.degCoef L.bases.heightCoef)
    (hA : ∀ x ∈ L.box.rect, A x = decodeLocalCoefficients field x) :
    finiteLowSlotFormWithBases L field rad height = lowSlotForm L A := by
  subst rad height
  exact finiteLowSlotForm_eq L hK field A hA

end

end AlpogeBuckmaster.Translation.EnergyLeaf
