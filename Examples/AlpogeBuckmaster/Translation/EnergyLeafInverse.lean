import Certificate.EnergyLeafInverse
import NumericalCertificates.Auxiliary
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace AlpogeBuckmaster.Translation.EnergyLeaf
open NumericalCertificates RealNode ComplexNode
open private constant addScalar signedProduct sumMaps determinant matrixEntry zeroMatrix addMatrix
  placeEntry adjugate divideAdjugate from Certificate.EnergyLeafInverse
open TensorMap (pipeMaps_eval pairMaps_eval)

private def scalarCoord : Coord [] := fun i => Fin.elim0 i

private local instance : Unique (Coord []) :=
  ⟨⟨scalarCoord⟩, fun _ => funext fun i => Fin.elim0 i⟩

private theorem singleton_eq (r : Tuple Tensor [a]) : r = .cons (r.get .here) .nil := by
  cases r with
  | cons v r => cases r; rfl

private theorem constant_eval (x : ℤ) (env : Tuple Tensor Γ) :
    ((constant x).eval env).get .here scalarCoord = (x : ℝ) := rfl

private theorem addScalar_eval (a b : Tensor R0) :
    (addScalar.eval (.cons a (.cons b .nil))).get .here scalarCoord =
      a scalarCoord + b scalarCoord := by
  change (∑ i : Coord [], ∑ j : Coord [], (a i + b j)) = _
  simp only [Fintype.sum_unique]
  rfl

private theorem signedProduct_eval (order : ℕ) (a b : Tensor R0) :
    ((signedProduct order).eval (.cons a (.cons b .nil))).get .here scalarCoord =
      (-1 : ℝ)^order * a scalarCoord * b scalarCoord := by
  change (∑ i : Coord [], ∑ j : Coord [], (↑((-1 : ℤ)^order) : ℝ) * a i * b j) = _
  simp only [Fintype.sum_unique, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

private theorem sumMaps_eval {s : Shape} (zero : TensorMap Γ [⟨.real,s⟩])
    (add : TensorMap [⟨.real,s⟩,⟨.real,s⟩] [⟨.real,s⟩])
    (xs : List (TensorMap Γ [⟨.real,s⟩])) (env : Tuple Tensor Γ) (o : Coord s)
    (hz : (zero.eval env).get .here o = 0)
    (ha : ∀ a b, (add.eval (.cons a (.cons b .nil))).get .here o = a o + b o) :
    ((sumMaps zero add xs).eval env).get .here o =
      (xs.map fun f => (f.eval env).get .here o).sum := by
  induction xs with
  | nil => exact hz
  | cons f xs ih =>
    change (((f.pairMaps (sumMaps zero add xs)).pipeMaps add).eval env).get .here o = _
    rw [pipeMaps_eval, pairMaps_eval, singleton_eq (f.eval env),
      singleton_eq ((sumMaps zero add xs).eval env)]
    change (add.eval (.cons _ (.cons _ .nil))).get .here o = _
    rw [ha, ih]
    rfl

private theorem signedPair_eval (order : ℕ) (f g : TensorMap Γ [R0])
    (env : Tuple Tensor Γ) :
    (((f.pairMaps g).pipeMaps (signedProduct order)).eval env).get .here scalarCoord =
      (-1 : ℝ)^order * (f.eval env).get .here scalarCoord * (g.eval env).get .here scalarCoord := by
  rw [pipeMaps_eval, pairMaps_eval, singleton_eq (f.eval env), singleton_eq (g.eval env)]
  exact signedProduct_eval _ _ _

private theorem determinant_eval (n : ℕ) (entry : Fin n → Fin n → TensorMap Γ [R0])
    (env : Tuple Tensor Γ) :
    ((determinant n entry).eval env).get .here scalarCoord =
      (Matrix.of fun i j => ((entry i j).eval env).get .here scalarCoord).det := by
  induction n with
  | zero => rw [Matrix.det_fin_zero]; rfl
  | succ n ih =>
    rw [determinant, sumMaps_eval _ _ _ _ _ (constant_eval 0 env) addScalar_eval,
      List.map_ofFn, List.sum_ofFn, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [Function.comp_apply, signedPair_eval, ih]
    rfl

private theorem matrixEntry_eval (g : Tensor (Mat n n)) (i j : Fin n) :
    ((matrixEntry i j).eval (.cons g .nil)).get .here scalarCoord = g (pairCoord i j) :=
  sum_delta_matrix g i j

private def gate (i j : Fin n) : ℝ := ((if (i.val : ℤ)-j.val=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i j = if i=j then 1 else 0 := by
  by_cases h : i=j
  · simp [gate, h]
  · have hv : i.val ≠ j.val := fun eq => h (Fin.ext eq)
    simp [gate, sub_eq_zero, h, hv]

private theorem addMatrix_eval (a b : Tensor (Mat n n)) (i j : Fin n) :
    ((addMatrix n).eval (.cons a (.cons b .nil))).get .here (pairCoord i j) =
      a (pairCoord i j) + b (pairCoord i j) := by
  change (∑ u : Coord [n,n], ∑ v : Coord [n,n],
    (a u + b v) * gate i (u 0) * gate j (u 1) * gate i (v 0) * gate j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin n, ∑ y : Fin n, ∑ t : Fin n, ∑ s : Fin n,
    (a (pairCoord x y) + b (pairCoord t s)) * gate i x * gate j y * gate i t * gate j s) = _
  simp [gate_eq, mul_ite]

private theorem placeEntry_eval (i j x y : Fin n) (a : Tensor R0) :
    ((placeEntry i j).eval (.cons a .nil)).get .here (pairCoord x y) =
      if x = i ∧ y = j then a scalarCoord else 0 := by
  change (∑ u : Coord [], a u * gate x i * gate y j) = _
  rw [Fintype.sum_unique]
  change a scalarCoord * gate x i * gate y j = _
  by_cases hx : x = i <;> by_cases hy : y = j <;> simp [gate_eq, hx, hy]

/-- The assembled real matrix contains the indicated scalar expression at each entry. -/
theorem matrixEntries_eval (n : ℕ) (entry : Fin n → Fin n → TensorMap Γ [R0])
    (env : Tuple Tensor Γ) (i j : Fin n) :
    ((matrixEntries n entry).eval env).get .here (pairCoord i j) =
      ((entry i j).eval env).get .here scalarCoord := by
  have sum_eval (xs : List (TensorMap Γ [Mat n n])) :=
    sumMaps_eval (zeroMatrix n) (addMatrix n) xs env (pairCoord i j) rfl
      (fun a b => addMatrix_eval a b i j)
  rw [matrixEntries, sum_eval, List.map_ofFn, List.sum_ofFn]
  calc
    _ = ∑ x : Fin n, ∑ y : Fin n,
        if i = x ∧ j = y then ((entry x y).eval env).get .here scalarCoord else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Function.comp_apply, sum_eval, List.map_ofFn, List.sum_ofFn]
      apply Finset.sum_congr rfl
      intro y _
      rw [Function.comp_apply, pipeMaps_eval, singleton_eq ((entry x y).eval env)]
      exact placeEntry_eval x y i j _
    _ = _ := by simp [ite_and]

private def realMatrix (g : Tensor (Mat n n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => g (pairCoord i j)

private theorem adjugate_eval (g : Tensor (Mat n n)) (i j : Fin n) :
    ((adjugate n).eval (.cons g .nil)).get .here (pairCoord i j) =
      (realMatrix g).adjugate i j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [adjugate, matrixEntries_eval, signedPair_eval, constant_eval, Int.cast_one, mul_one,
      determinant_eval, Matrix.adjugate_fin_succ_eq_det_submatrix]
    congr 2
    ext a b
    exact matrixEntry_eval g (j.succAbove a) (i.succAbove b)

private theorem divideAdjugate_eval (d : Tensor R0) (a : Tensor (Mat n n)) (i j : Fin n) :
    ((divideAdjugate n).eval (.cons d (.cons a .nil))).get .here (pairCoord i j) =
      Complex.ofReal (a (pairCoord i j) / d scalarCoord) := by
  change (∑ s : Coord [], ∑ u : Coord [n,n],
    (Complex.ofReal (a u / d s)) * (gate i (u 0) : ℂ) * (gate j (u 1) : ℂ)) = _
  rw [Fintype.sum_unique, sumMatrix]
  change (∑ x : Fin n, ∑ y : Fin n, (Complex.ofReal (a (pairCoord x y) / d scalarCoord)) *
    (gate i x : ℂ) * (gate j y : ℂ)) = _
  simp [gate_eq, apply_ite Complex.ofReal, mul_ite]

/-- The finite inverse evaluates to Mathlib's inverse, including at a singular matrix. -/
theorem gramInverse_eval (g : Tensor (Mat n n)) (i j : Fin n) :
    ((gramInverse n).eval (.cons g .nil)).get .here (pairCoord i j) =
      ((Matrix.of fun x y => g (pairCoord x y)).map Complex.ofReal)⁻¹ i j := by
  rw [gramInverse, pipeMaps_eval, pairMaps_eval,
    singleton_eq ((determinant n matrixEntry).eval (.cons g .nil)),
    singleton_eq ((adjugate n).eval (.cons g .nil))]
  change ((divideAdjugate n).eval (.cons _ (.cons _ .nil))).get .here (pairCoord i j) = _
  rw [divideAdjugate_eval, adjugate_eval, determinant_eval]
  have hd : (Matrix.of fun x y =>
      ((matrixEntry x y).eval (.cons g .nil)).get .here scalarCoord) = realMatrix g := by
    ext x y
    exact matrixEntry_eval g x y
  rw [hd]
  change Complex.ofReal ((realMatrix g).adjugate i j / (realMatrix g).det) =
    ((realMatrix g).map Complex.ofReal)⁻¹ i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, Complex.ofReal_div,
    div_eq_mul_inv, mul_comm]
  have hdet : Complex.ofReal (realMatrix g).det =
      ((realMatrix g).map Complex.ofReal).det :=
    Complex.ofRealHom.map_det (realMatrix g)
  have hadj : Complex.ofReal ((realMatrix g).adjugate i j) =
      ((realMatrix g).map Complex.ofReal).adjugate i j :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
      (Complex.ofRealHom.map_adjugate (realMatrix g))
  rw [hdet, hadj]

end AlpogeBuckmaster.Translation.EnergyLeaf
