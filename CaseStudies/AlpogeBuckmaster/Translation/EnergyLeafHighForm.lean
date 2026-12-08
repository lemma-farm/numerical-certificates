import Certificate.EnergyLeafHighForm
import Translation.EnergyLeafMomentData
import Translation.EnergyLeafInverse
import Translation.EnergyLeafScalarPrograms

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode ComplexNode Matrix CellPolynomials
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellEnergy
open TensorMap (pipeMaps_eval)
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
open private scaled gramEntry rowForm testForm pairRow radialOuterRow heightOuterRow
  combine lowRowMap faceComp frameTurnInt angularMap unitMap curlMap componentEntry
  from Certificate.EnergyLeafHighForm

noncomputable section

@[simp] theorem complexFinSum_eval (n : ℕ) (f : Fin n → ComplexMap P) (w : Tensor P) :
    readComplex (complexFinSum n f) w = ∑ i, readComplex (f i) w := by
  rw [complexFinSum, complexSum_eval, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem scaled_eval (r : RealMap P) (z : ComplexMap P) (w : Tensor P) :
    readComplex (scaled r z) w = (readReal r w : ℂ) * readComplex z w := by
  simp [scaled]

private theorem readComplex_pipe (a : TensorMap [P] [T]) (f : ComplexMap T) (w : Tensor P) :
    readComplex (a.pipeMaps f) w = readComplex f ((a.eval (.cons w .nil)).get .here) := by
  unfold readComplex
  rw [pipeMaps_eval]
  cases a.eval (.cons w .nil) with | cons t tail => cases tail; rfl

private theorem inverseEntry_eval (g : Tensor (CMat n n)) (i j : Fin n) :
    readComplex (AssemblyRows.rowCoefficient i j) g = g (pairCoord i j) := by
  change (∑ o : Coord [n,n], gateC (o 0) i * gateC (o 1) j * g o) = _
  simp_rw [sumMatrix]
  change (∑ u : Fin n, ∑ v : Fin n,
    gateC u i * gateC v j * g (pairCoord u v)) = _
  simp [gateC_eq, ite_mul]

private theorem inverse_submatrix [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (g : Matrix A A ℂ) (e : B ≃ A) :
    (g.submatrix e e)⁻¹ = (g⁻¹).submatrix e e := by
  simp only [Matrix.inv_def, Matrix.det_submatrix_equiv_self, Matrix.adjugate_submatrix_equiv_self]
  rfl

private theorem gramEntry_eval [Fintype A] [DecidableEq A] (index : A ≃ Fin n)
    (gram : A → A → RealMap P) (w : Tensor P) (i j : A) :
    readComplex (gramEntry index gram i j) w =
      ((Matrix.of fun u v => (readReal (gram u v) w : ℂ))⁻¹) i j := by
  unfold gramEntry
  rw [readComplex_pipe, inverseEntry_eval, pipeMaps_eval]
  let g := ((matrixEntries n fun u v => gram (index.symm u) (index.symm v)).eval
    (.cons w .nil)).get .here
  have same : (Matrix.of fun u v => g (pairCoord u v)).map Complex.ofReal =
      (Matrix.of fun u v => (readReal (gram u v) w : ℂ)).submatrix index.symm index.symm := by
    apply Matrix.ext
    intro u v
    change (g (pairCoord u v) : ℂ) = (readReal (gram (index.symm u) (index.symm v)) w : ℂ)
    exact congrArg Complex.ofReal (matrixEntries_eval n _ (.cons w .nil) u v)
  have entries : ∀ (x : Tuple Tensor [Mat n n]), x = .cons (x.get .here) .nil := by
    intro x
    cases x with | cons t tail => cases tail; rfl
  rw [entries ((matrixEntries n _).eval _)]
  change ((gramInverse n).eval (.cons g .nil)).get .here (pairCoord (index i) (index j)) = _
  rw [gramInverse_eval, same, inverse_submatrix]
  simp

private theorem rowForm_eval [Fintype A] (index : A ≃ Fin n)
    (rows : A → D → ComplexMap P) (gram : A → A → ComplexMap P)
    (w : Tensor P) (d d' : D) :
    readComplex (rowForm index rows gram d d') w =
      formOfRows (fun i j => readComplex (rows i j) w)
        (Matrix.of fun i j => readComplex (gram i j) w) d d' := by
  simp only [rowForm, formOfRows, complexFinSum_eval, complexMul_eval, complexConj_eval]
  let f := fun i j => (starRingEnd ℂ) (readComplex (rows i d) w) *
    readComplex (gram i j) w * readComplex (rows j d') w
  change (∑ i, ∑ j, f (index.symm i) (index.symm j)) = ∑ i, ∑ j, f i j
  calc
    (∑ i, ∑ j, f (index.symm i) (index.symm j)) = ∑ i, ∑ j, f (index.symm i) j :=
      Finset.sum_congr rfl (fun i _ => index.symm.sum_comp (f (index.symm i)))
    _ = ∑ i, ∑ j, f i j := index.symm.sum_comp (fun i => ∑ j, f i j)

private theorem testForm_eval [Fintype A] [DecidableEq A] (index : A ≃ Fin n)
    (rows : A → D → ComplexMap P) (gram : A → A → RealMap P)
    (w : Tensor P) (d d' : D) :
    readComplex (testForm index rows gram d d') w =
      testSupForm (fun i j => readComplex (rows i j) w)
        (Matrix.of fun i j => (readReal (gram i j) w : ℂ)) d d' := by
  simp only [testForm, rowForm_eval, testSupForm]
  apply congrArg (fun g => formOfRows (fun i j => readComplex (rows i j) w) g d d')
  apply Matrix.ext
  intro i j
  exact gramEntry_eval index gram w i j

private theorem combine_eval (f g : Fin 3 → Fin 3 → ComplexMap P) (w : Tensor P) :
    readComplex (combine f g) w =
      ∑ i, ∑ j, readComplex (f i j) w * readComplex (g i j) w := by
  simp only [combine, complexFinSum_eval, complexMul_eval]

private theorem lowRowMap_eval [DecidableEq D] {modes : Finset ℤ} (I : LowIndex D modes Q q)
    (n : modes) (C : Fin 3 → Fin 3 → ComplexMap P)
    (w : Tensor P) (jl : Fin (Q+1) × Fin (Q+1)) (d : D) :
    readComplex (lowRowMap (I.strainSlot n) C jl d) w =
      lowRow I n (fun a b => readComplex (C a b) w) jl.1 jl.2 d := by
  simp only [lowRowMap, combine_eval, lowRow, complexLiteral_eval]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split <;> rfl

private theorem faceComp_eval (C : Fin 3 → Fin 3 → ComplexMap P)
    (row : Fin 2 → Fin 3 → Fin 3 → Fin (q+1) → D → ComplexMap P)
    (w : Tensor P) (e : Fin 2) (j : Fin (q+1)) (d : D) :
    readComplex (faceComp C row e j d) w =
      ∑ a, ∑ b, readComplex (C a b) w * readComplex (row e a b j d) w := by
  simp only [faceComp, combine_eval]

private theorem frameTurnInt_eq (c b : Fin 3) : (frameTurnInt c b : ℝ) = frameTurn c b := by
  simp only [frameTurnInt, frameTurn]
  split_ifs <;> norm_num

private theorem angularMap_eval (k : ℤ) (C : Fin 3 → Fin 3 → ComplexMap P)
    (w : Tensor P) (a' b' : Fin 3) :
    readComplex (angularMap k C a' b') w =
      angularArray (k : ℝ) (fun a b => readComplex (C a b) w) a' b' := by
  simp only [angularMap, angularArray, combine_eval, complexLiteral_eval]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply congrArg (fun z => readComplex (C a b) w * z)
  apply Complex.ext
  · simp only [angularComb, Complex.sub_re, Int.cast_sub, Int.cast_neg]
    by_cases ha : a' = a <;> by_cases hb : b' = b <;>
      simp [ha, hb, frameTurnInt_eq]
  · by_cases ha : a' = a <;> by_cases hb : b' = b <;>
      simp [angularComb, ha, hb, Complex.mul_im]

private theorem unitMap_eval (w : Tensor P) (a b a' b' : Fin 3) :
    readComplex (unitMap a b a' b') w = unitArray a b a' b' := by
  simp only [unitMap, unitArray, complexLiteral_eval]
  split <;> rfl

private theorem curlMap_eval (w : Tensor P) (i a b : Fin 3) :
    readComplex (curlMap i a b) w = curlArray i a b := by
  simp only [curlMap, curlArray, Breakdown.CellCert.permSign, complexLiteral_eval]
  split_ifs <;> apply Complex.ext <;> norm_num


private theorem pairRow_eval [DecidableEq D] {modes : Finset ℤ}
    (I : LowIndex D modes Q q) (n : modes) (C : Fin 3 → Fin 3 → ComplexMap P)
    (m : ComponentTestMomentMaps P Q A) (w : Tensor P) (i : A) (d : D) :
    readComplex (pairRow m (lowRowMap (I.strainSlot n) C) i d) w =
      (m.decode w).pairRow I n (fun a b => readComplex (C a b) w) i d := by
  simp only [pairRow, ComponentTestMoments.pairRow, complexFinSum_eval, scaled_eval,
    ComponentTestMomentMaps.decode, lowRowMap_eval]

private theorem radialOuterRow_eval [DecidableEq D] {modes : Finset ℤ}
    (I : LowIndex D modes Q q) (n : modes) (C : Fin 3 → Fin 3 → ComplexMap P)
    (m : ComponentMomentMaps P Q q) (w : Tensor P)
    (row : Fin 2 → Fin 3 → Fin 3 → Fin (q+1) → D → ComplexMap P)
    (h : ∀ e a b j d, readComplex (row e a b j d) w = I.radialFaceRow n e a b j d)
    (jl : Fin Q × Fin (q+1)) (d : D) :
    readComplex (radialOuterRow m (lowRowMap (I.strainSlot n) C) (faceComp C row) jl d) w =
      (m.decode w).radialOuterRow I n (fun a b => readComplex (C a b) w) jl.1 jl.2 d := by
  change readComplex (complexAdd _ _) w = _
  simp only [ComponentMoments.radialOuterRow, complexAdd_eval, complexFinSum_eval,
    scaled_eval, faceComp_eval, radialFaceComp, h, pairRow_eval I, ComponentMomentMaps.decode]

private theorem heightOuterRow_eval [DecidableEq D] {modes : Finset ℤ}
    (I : LowIndex D modes Q q) (n : modes) (C : Fin 3 → Fin 3 → ComplexMap P)
    (m : ComponentMomentMaps P Q q) (w : Tensor P)
    (row : Fin 2 → Fin 3 → Fin 3 → Fin (q+1) → D → ComplexMap P)
    (h : ∀ e a b j d, readComplex (row e a b j d) w = I.heightFaceRow n e a b j d)
    (jl : Fin (q+1) × Fin (Q+1)) (d : D) :
    readComplex (heightOuterRow m (lowRowMap (I.strainSlot n) C) (faceComp C row) jl d) w =
      (m.decode w).heightOuterRow I n (fun a b => readComplex (C a b) w) jl.1 jl.2 d := by
  change readComplex (complexAdd _ _) w = _
  simp only [ComponentMoments.heightOuterRow, complexAdd_eval, complexFinSum_eval,
    scaled_eval, faceComp_eval, heightFaceComp, h, pairRow_eval I, ComponentMomentMaps.decode]

private theorem literalZero_eval (w : Tensor P) :
    readComplex (complexLiteral 0 0) w = 0 := by
  simp only [complexLiteral_eval]
  rfl

private theorem componentEntry_eval [DecidableEq D] {modes : Finset ℤ}
    (I : LowIndex D modes Q q) (n : modes) (C : Fin 3 → Fin 3 → ComplexMap P)
    (m : ComponentMomentMaps P Q q) (w : Tensor P)
    (radialFaceRow heightFaceRow : Fin 2 → Fin 3 → Fin 3 → Fin (q+1) → D → ComplexMap P)
    (hr : ∀ e a b j d, readComplex (radialFaceRow e a b j d) w = I.radialFaceRow n e a b j d)
    (hz : ∀ e a b j d, readComplex (heightFaceRow e a b j d) w = I.heightFaceRow n e a b j d)
    (haxis : readReal m.onAxis w = if (m.decode w).onAxis then 1 else 0)
    (azimuthOrder : ℕ) (d d' : D) :
    readComplex (componentEntry m (I.strainSlot n) radialFaceRow heightFaceRow
      (n.val * (azimuthOrder : ℤ)) C d d') w =
      (m.decode w).componentForm I n (fun a b => readComplex (C a b) w) azimuthOrder d d' := by
  have angle : ((n.val * (azimuthOrder : ℤ) : ℤ) : ℝ) = azimuth azimuthOrder n := by
    simp [azimuth]
  have diagonal (i j : Fin (Q+1) × Fin (Q+1)) :
      readComplex (if i = j then realToComplex m.radiusInverse else complexLiteral 0 0) w =
        if i = j then (readReal m.radiusInverse w : ℂ) else 0 := by
    split
    · exact realToComplex_eval m.radiusInverse w
    · exact literalZero_eval w
  simp only [componentEntry, ComponentMoments.componentForm, complexAdd_eval, scaled_eval, rowForm_eval,
    testForm_eval, realToComplex_eval, realSub_eval, realLiteral_eval, Int.cast_one, lowRowMap_eval I,
    pairRow_eval I, radialOuterRow_eval I n C m w radialFaceRow hr,
    heightOuterRow_eval I n C m w heightFaceRow hz, angularMap_eval, angle, diagonal,
    haxis, Matrix.add_apply]
  cases (m.decode w).onAxis <;>
    simp [ComponentMomentMaps.decode, ComponentTestMomentMaps.decode, add_assoc] <;> rfl

/-- The finite high contribution reads its two floors, moments, and face rows
from one tensor and agrees with the corresponding energy form entry. -/
theorem highEnergyEntry_eval [DecidableEq D] {modes : Finset ℤ}
    (I : LowIndex D modes Q q) (m : ComponentMomentMaps P Q q)
    (modeIndex : modes ≃ Fin nm)
    (radialFaceRow heightFaceRow : modes → Fin 2 → Fin 3 → Fin 3 → Fin (q+1) → D → ComplexMap P)
    (azimuthOrder : ℕ) (energyFloor vorticityFloor : RealMap P) (w : Tensor P)
    (hr : ∀ n e a b j d, readComplex (radialFaceRow n e a b j d) w = I.radialFaceRow n e a b j d)
    (hz : ∀ n e a b j d, readComplex (heightFaceRow n e a b j d) w = I.heightFaceRow n e a b j d)
    (haxis : readReal m.onAxis w = if (m.decode w).onAxis then 1 else 0)
    (d d' : D) :
    readComplex (highEnergyEntry m modeIndex I.strainSlot radialFaceRow heightFaceRow
      azimuthOrder energyFloor vorticityFloor d d') w =
      (m.decode w).energyForm I azimuthOrder (fun _ => readReal energyFloor w)
        (fun _ => readReal vorticityFloor w) (fun _ => 0) d d' := by
  have comp (n : modes) (C : Fin 3 → Fin 3 → ComplexMap P) :=
    componentEntry_eval I n C m w (radialFaceRow n) (heightFaceRow n) (hr n) (hz n) haxis
      azimuthOrder d d'
  simp only [highEnergyEntry, complexFinSum_eval, complexAdd_eval, scaled_eval,
    comp, unitMap_eval, curlMap_eval,
    ComponentMoments.energyForm, Matrix.sum_apply, Matrix.add_apply,
    Matrix.smul_apply, Complex.ofReal_zero, zero_smul, sub_zero]
  exact modeIndex.symm.sum_comp (fun n =>
    (readReal energyFloor w : ℂ) *
      (∑ a : Fin 3, ∑ b : Fin 3, (m.decode w).componentForm I n (unitArray a b) azimuthOrder d d') +
    (readReal vorticityFloor w : ℂ) *
      (∑ i : Fin 3, (m.decode w).componentForm I n (curlArray i) azimuthOrder d d'))

end
end AlpogeBuckmaster.Translation.EnergyLeaf
