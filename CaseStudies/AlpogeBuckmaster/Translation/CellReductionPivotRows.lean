import Translation.CellReductionPivotArithmetic
import Translation.TreeRelationRows
import Auxiliary.ComplexEnclosureRows
import Translation.CellParam

namespace AlpogeBuckmaster.Translation.CellReductionPivot
open NumericalCertificates
open TensorMap (pipeMaps_eval pairMaps_eval)
open CellReductionCredit (scalarAt_eval)
open ComplexNode.CoordinateEvaluation (sum_scalar rowAxis colAxis)
open private complexGate complexGate_eq sum_complex_gate_matrix from Auxiliary.ComplexEnclosureRows
open ComplexNode (CMat)
open CellReductionCredit (ScalarMap scalarAt constant)
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open Polynomial
noncomputable section

private abbrev CMap (P : TensorTy) := ScalarMap P × ScalarMap P

private def CMap.eval (f : CMap P) (w : Tensor P) : ℂ := ⟨scalarAt f.1 w,scalarAt f.2 w⟩
private def CMap.real (x : ScalarMap P) : CMap P := (x,constant 0)
private def CMap.imag (x : ScalarMap P) : CMap P := (constant 0,x)
private def CMap.add (u v : CMap P) : CMap P := (binary .add u.1 v.1,binary .add u.2 v.2)
private def CMap.sub (u v : CMap P) : CMap P := (binary .sub u.1 v.1,binary .sub u.2 v.2)
private def CMap.scale (a : ScalarMap P) (u : CMap P) : CMap P := (binary .mul a u.1,binary .mul a u.2)

private def CMap.sum (u : List (CMap P)) : CMap P :=
  (finiteSum (u.map Prod.fst), finiteSum (u.map Prod.snd))

@[simp] private theorem CMap.eval_real (x : ScalarMap P) (w : Tensor P) :
    (real x).eval w = (scalarAt x w : ℂ) := by apply Complex.ext <;> simp [eval, real]

@[simp] private theorem CMap.eval_imag (x : ScalarMap P) (w : Tensor P) :
    (imag x).eval w = (scalarAt x w : ℂ) * Complex.I := by apply Complex.ext <;> simp [eval, imag, Complex.mul_re, Complex.mul_im]

@[simp] private theorem CMap.eval_add (u v : CMap P) (w : Tensor P) :
    (add u v).eval w = u.eval w + v.eval w := by apply Complex.ext <;> simp [eval, add, Arithmetic.scalar]

@[simp] private theorem CMap.eval_sub (u v : CMap P) (w : Tensor P) :
    (sub u v).eval w = u.eval w - v.eval w := by apply Complex.ext <;> simp [eval, sub, Arithmetic.scalar]

@[simp] private theorem CMap.eval_scale (a : ScalarMap P) (u : CMap P) (w : Tensor P) :
    (scale a u).eval w = (scalarAt a w : ℂ) * u.eval w := by apply Complex.ext <;> simp [eval, scale, Arithmetic.scalar,
      Complex.mul_re, Complex.mul_im]

@[simp] private theorem CMap.eval_sum (u : List (CMap P)) (w : Tensor P) :
    (sum u).eval w = (u.map (fun x => x.eval w)).sum := by
  induction u with
  | nil => apply Complex.ext <;> simp [eval, sum]
  | cons x u ih =>
    have eq : sum (x :: u) = add x (sum u) := rfl
    rw [eq, eval_add, ih, List.map_cons, List.sum_cons]

/-- The geometry-dependent scalar parts of the relation rows, with exponents
and mode geometry fixed at the finite plan level. -/
structure RowMaps (P : TensorTy) (L : CellLayout) where
  axis : Bool
  radial : Fin L.segCount → Bool
  turn : L.modes → ℤ
  radialStiff : ℕ → ℕ → ScalarMap P
  heightStiff : ℕ → ℕ → ScalarMap P
  radialShift : ℕ → ℕ → ScalarMap P
  radialBoundary : Bool → ℕ → ScalarMap P
  heightBoundary : Bool → ℕ → ScalarMap P
  radialMoment : ℕ → ℕ → ScalarMap P
  heightMoment : ℕ → ℕ → ScalarMap P
  radialDerivative : ℕ → ℕ → ScalarMap P
  heightDerivative : ℕ → ℕ → ScalarMap P
  axisBoundary : ℕ → ScalarMap P
  axisStiff : ℕ → ℕ → ScalarMap P
  axisMoment : ℕ → ℕ → ScalarMap P
  faceLevel : Fin L.segCount → ScalarMap P
  faceCoef : Fin L.segCount → ℕ → ℕ → ScalarMap P
  facePair : Fin L.segCount → Fin 4 → ℕ → ℕ → ScalarMap P

/-- Selection of a structural datum is a literal in the emitted program. -/
private def datum {L : CellLayout} [DecidableEq L.Datum] (d target : L.Datum) : CMap P :=
  CMap.real (constant (if d = target then 1 else 0))

private def zero : CMap P := CMap.real (constant 0)

private def strain (L : CellLayout) [DecidableEq L.Datum] (d : L.Datum)
    (n : L.modes) (a b : Fin 3) (j l : ℕ) : CMap P :=
  if h : j < L.degCoef + 1 ∧ l < L.degCoef + 1 then
    datum (CellDatum.lowStrain n a b ⟨j,h.1⟩ ⟨l,h.2⟩) d else zero

private def velocity (L : CellLayout) [DecidableEq L.Datum] (d : L.Datum)
    (n : L.modes) (a : Fin 3) (j l : ℕ) : CMap P :=
  if h : j < L.degCoef ∧ l < L.degCoef then
    datum (CellDatum.lowVelocity n a ⟨j,h.1⟩ ⟨l,h.2⟩) d else zero

private def extra (L : CellLayout) [DecidableEq L.Datum] (d : L.Datum)
    (n : L.modes) (e : Fin 4) (a : Fin 3) (j : ℕ) : CMap P :=
  if h : j < L.degCoef + 1 then datum (CellDatum.extraVelocity n e a ⟨j,h⟩) d else zero

private def stream (L : CellLayout) [DecidableEq L.Datum] (d : L.Datum) :
    Option (Fin L.cornerCount) → CMap P
  | none => zero
  | some c => datum (CellDatum.cornerStream c) d

private def turning (L : CellLayout) [DecidableEq L.Datum] (d : L.Datum)
    (turn : ℤ) (n : L.modes) (a : Fin 3) (j l : ℕ) : CMap P :=
  let angular := CMap.imag (binary .mul (constant turn) (velocity L d n a j l).1)
  if a = 0 then angular.sub (velocity L d n 1 j l)
  else if a = 1 then angular.add (velocity L d n 0 j l)
  else angular

private def sumRange (q : ℕ) (f : ℕ → CMap P) : CMap P := CMap.sum (List.ofFn (fun i : Fin q => f i))
private def sumFin (q : ℕ) (f : Fin q → CMap P) : CMap P := CMap.sum (List.ofFn f)

private def nativeZeroMode (L : CellLayout) : Option L.modes :=
  if h : (0 : ℤ) ∈ L.modes then some ⟨0,h⟩ else none

private theorem nativeZeroMode_eq (L : CellLayout) : nativeZeroMode L = L.zeroMode := by
  by_cases h : (0 : ℤ) ∈ L.modes <;> simp [nativeZeroMode, CellLayout.zeroMode, h]

private def rowMap (L : CellLayout) [DecidableEq L.Datum] (a : RowMaps P L)
    (d : L.Datum) (ρ : L.RelIndex) : CMap P :=
  match ρ with
  | .inl x => if x.2.2.1.val = 0 then zero else
      (velocity L d x.1 x.2.1 x.2.2.1 x.2.2.2).sub
      (sumRange (L.degCoef+1) fun i => CMap.scale (a.radialStiff x.2.2.1 i) (strain L d x.1 x.2.1 0 i x.2.2.2))
  | .inr (.inl x) => if x.2.2.2.val = 0 then zero else
      (velocity L d x.1 x.2.1 x.2.2.1 x.2.2.2).sub
      (sumRange (L.degCoef+1) fun i => CMap.scale (a.heightStiff x.2.2.2 i) (strain L d x.1 x.2.1 2 x.2.2.1 i))
  | .inr (.inr (.inl x)) =>
      (sumRange (L.degCoef+1) fun i => CMap.scale (a.radialShift i x.2.2.1) (strain L d x.1 x.2.1 1 i x.2.2.2)).sub
        (turning L d (a.turn x.1) x.1 x.2.1 x.2.2.1 x.2.2.2)
  | .inr (.inr (.inr (.inl x))) =>
      sumFin 3 (fun i => strain L d x.1 i i x.2.1 x.2.2)
  | .inr (.inr (.inr (.inr (.inl x)))) =>
      match nativeZeroMode L with
      | none => zero
      | some n0 => strain L d n0 2 1 x.1 x.2
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) =>
      if a.axis ∧ x.2.2.2.val = L.degCoef then zero else
        (((CMap.scale (a.radialBoundary true x.2.2.2) (extra L d x.1 1 x.2.1 x.2.2.1)).sub
          (CMap.scale (a.radialBoundary false x.2.2.2) (extra L d x.1 0 x.2.1 x.2.2.1))).sub
          (sumRange L.degCoef fun j => CMap.scale (a.radialDerivative x.2.2.2 j) (velocity L d x.1 x.2.1 j x.2.2.1))).sub
          (sumRange (L.degCoef+1) fun j => CMap.scale (a.radialMoment x.2.2.2 j) (strain L d x.1 x.2.1 0 j x.2.2.1))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) =>
      (((CMap.scale (a.heightBoundary true x.2.2.2) (extra L d x.1 3 x.2.1 x.2.2.1)).sub
        (CMap.scale (a.heightBoundary false x.2.2.2) (extra L d x.1 2 x.2.1 x.2.2.1))).sub
        (sumRange L.degCoef fun j => CMap.scale (a.heightDerivative x.2.2.2 j) (velocity L d x.1 x.2.1 x.2.2.1 j))).sub
        (sumRange (L.degCoef+1) fun j => CMap.scale (a.heightMoment x.2.2.2 j) (strain L d x.1 x.2.1 2 x.2.2.1 j))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) =>
      match nativeZeroMode L with
      | none => zero
      | some n0 => if a.axis = false then zero else
        ((CMap.scale (a.axisBoundary x.2.2) (extra L d n0 1 (if x.1 = 0 then 0 else 1) x.2.1)).sub
          (sumRange (L.degCoef+1) fun j => CMap.scale (a.axisStiff x.2.2 j)
            (if x.1 = 0 then strain L d n0 1 1 j x.2.1 else zero.sub (strain L d n0 0 1 j x.2.1)))).sub
          (sumRange (L.degCoef+1) fun j => CMap.scale (a.axisMoment x.2.2 j)
            (strain L d n0 (if x.1 = 0 then 0 else 1) 0 j x.2.1))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))))) =>
      match nativeZeroMode L with
      | none => zero
      | some n0 => if a.radial s then
        ((CMap.scale (binary .div (a.faceLevel s) (a.faceCoef s 0 0))
          (datum (CellDatum.sideVelocity n0 s 0 ⟨0,by omega⟩) d)).add
            (stream L d (L.segEnd s 1))).sub (stream L d (L.segEnd s 0))
        else
        ((CMap.scale (binary .div (constant 1) (a.faceCoef s 1 1))
          ((datum (CellDatum.sideVelocity n0 s 2 ⟨1,by omega⟩) d).sub
            (CMap.scale (binary .div (a.faceCoef s 1 0) (a.faceCoef s 0 0))
              (datum (CellDatum.sideVelocity n0 s 2 ⟨0,by omega⟩) d)))).sub
          (stream L d (L.segEnd s 1))).add (stream L d (L.segEnd s 0))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))) =>
      if ¬ (x.2.1.val = 0 ∧ a.axis) ∧ (if x.2.1.val < 2 then x.2.2.2.val ≤ L.degSide
        else if a.axis then x.2.2.2.val ≤ L.degSide else x.2.2.2.val ≤ L.degSide + 1) then
      (extra L d x.1 x.2.1 x.2.2.1 x.2.2.2).sub
        (CMap.sum ((L.sideSegments x.2.1).toList.map fun s => sumFin (L.degSide+2) fun i =>
          CMap.scale (a.facePair s x.2.1 x.2.2.2 i) (datum (CellDatum.sideVelocity x.1 s x.2.2.1 i) d)))
      else zero

/-- Each scalar view is interpreted at the same candidate as the basis data. -/
structure RowMaps.Matches {L : CellLayout} (a : RowMaps P L)
    (t : TreeRelationRows.Input L) (w : Tensor P) : Prop where
  axis : a.axis = true ↔ L.box.r₁ = 0
  radial : ∀ s, a.radial s = (L.segment s).radial
  turn : ∀ n, (a.turn n : ℝ) = Breakdown.CellCert.CellAnalysis.azimuth L.order n
  radialStiff : ∀ j i, scalarAt (a.radialStiff j i) w = TreeRelationRows.radialStiff t j i / radialEigen L.box j
  heightStiff : ∀ j i, scalarAt (a.heightStiff j i) w = TreeRelationRows.heightStiff t j i / heightEigen L.box j
  radialShift : ∀ i j, scalarAt (a.radialShift i j) w = TreeRelationRows.radialShift t i j
  radialBoundary : ∀ hi i, scalarAt (a.radialBoundary hi i) w =
    (TreeRelationRows.radialBetaPoly L i).eval (if hi then L.box.r₂ else L.box.r₁)
  heightBoundary : ∀ hi i, scalarAt (a.heightBoundary hi i) w =
    (if hi then L.box.z₂ else L.box.z₁)^i
  radialMoment : ∀ i j, scalarAt (a.radialMoment i j) w =
    TreeRelationRows.radialProductMoment t (TreeRelationRows.radialBetaPoly L i) j
  heightMoment : ∀ i j, scalarAt (a.heightMoment i j) w =
    TreeRelationRows.heightProductMoment t (X ^ i) j
  radialDerivative : ∀ i j, scalarAt (a.radialDerivative i j) w =
    TreeRelationRows.radialProductMoment t (TreeRelationRows.radialBetaPoly L i).derivative j
  heightDerivative : ∀ i j, scalarAt (a.heightDerivative i j) w =
    TreeRelationRows.heightProductMoment t (derivative (X ^ i)) j
  axisBoundary : ∀ i, scalarAt (a.axisBoundary i) w = (X * X ^ i : Polynomial ℝ).eval L.box.r₂
  axisStiff : ∀ i j, scalarAt (a.axisStiff i j) w =
    TreeRelationRows.radialProductMoment t (X * derivative (X * X ^ i)) j
  axisMoment : ∀ i j, scalarAt (a.axisMoment i j) w =
    TreeRelationRows.radialProductMoment t (X * X ^ i) j
  faceLevel : ∀ s, scalarAt (a.faceLevel s) w = (L.segment s).level
  faceCoef : ∀ s i j, scalarAt (a.faceCoef s i j) w = TreeRelationRows.testCoef t s i j
  facePair : ∀ s e i j, scalarAt (a.facePair s e i j) w = TreeRelationRows.segmentTestPair t s e i j

@[simp] private theorem eval_datum (L : CellLayout) [DecidableEq L.Datum] (d v : L.Datum) (w : Tensor P) :
    (datum (P := P) v d).eval w = L.unitAt v d := by
  by_cases h : v = d
  · simp [datum, CellLayout.unitAt, h]
  · simp [datum, CellLayout.unitAt, h, Ne.symm h]

@[simp] private theorem eval_zero (w : Tensor P) : (zero (P := P)).eval w = 0 := by simp [zero]

@[simp] private theorem eval_strain (L : CellLayout) [DecidableEq L.Datum] (d : L.Datum)
    (n : L.modes) (a b : Fin 3) (j l : ℕ) (w : Tensor P) :
    (strain L d n a b j l).eval w = L.strainAt n a b j l d := by
  unfold strain CellLayout.strainAt
  split_ifs <;> simp

@[simp] private theorem eval_velocity (L : CellLayout) [DecidableEq L.Datum] (d : L.Datum)
    (n : L.modes) (a : Fin 3) (j l : ℕ) (w : Tensor P) :
    (velocity L d n a j l).eval w = L.velocityAt n a j l d := by
  by_cases h : j < L.degCoef ∧ l < L.degCoef <;>
    simp [velocity, CellLayout.velocityAt, h]

@[simp] private theorem eval_extra (L : CellLayout) [DecidableEq L.Datum] (d : L.Datum)
    (n : L.modes) (e : Fin 4) (a : Fin 3) (j : ℕ) (w : Tensor P) :
    (extra L d n e a j).eval w = L.extraAt n e a j d := by
  by_cases h : j < L.degCoef+1 <;> simp [extra, CellLayout.extraAt, h]

@[simp] private theorem eval_stream (L : CellLayout) [DecidableEq L.Datum] (d : L.Datum)
    (c : Option (Fin L.cornerCount)) (w : Tensor P) :
    (stream L d c).eval w = L.streamAt c d := by
  cases c <;> simp [stream, CellLayout.streamAt]

private theorem eval_velocity_real (L : CellLayout) [DecidableEq L.Datum] (d : L.Datum)
    (n : L.modes) (a : Fin 3) (j l : ℕ) (w : Tensor P) :
    (scalarAt (velocity L d n a j l).1 w : ℂ) = L.velocityAt n a j l d := by
  rw [← eval_velocity L d n a j l w]
  by_cases h : j < L.degCoef ∧ l < L.degCoef
  · simp only [velocity, dite_eq_left h, datum, CMap.eval_real]
    rfl
  · simp only [velocity, dite_eq_right h, zero, CMap.eval_real]
    rfl

@[simp] private theorem eval_turning (L : CellLayout) [DecidableEq L.Datum] (d : L.Datum)
    (k : ℤ) (n : L.modes) (a : Fin 3) (j l : ℕ) (w : Tensor P)
    (h : (k : ℝ) = Breakdown.CellCert.CellAnalysis.azimuth L.order n) :
    (turning L d k n a j l).eval w = L.turnRow n a j l d := by
  have angular (a' : Fin 3) :
      (CMap.imag (binary .mul (constant k) (velocity L d n a' j l).1)).eval w =
        (Breakdown.CellCert.CellAnalysis.azimuth L.order n : ℂ) * Complex.I * L.velocityAt n a' j l d := by
    rw [CMap.eval_imag, binary_eval, Arithmetic.scalar, CellReductionCredit.constant_eval, h,
      Complex.ofReal_mul, eval_velocity_real]
    ring
  fin_cases a <;> simp [turning, CellLayout.turnRow, angular, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]

@[simp] private theorem eval_sumRange (q : ℕ) (f : ℕ → CMap P) (w : Tensor P) :
    (sumRange q f).eval w = ∑ i ∈ Finset.range q, (f i).eval w := by
  simp only [sumRange, CMap.eval_sum, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => (f i).eval w) q

@[simp] private theorem eval_sumFin (q : ℕ) (f : Fin q → CMap P) (w : Tensor P) :
    (sumFin q f).eval w = ∑ i, (f i).eval w := by
  simp [sumFin, List.map_ofFn, List.sum_ofFn]

private theorem rowMap_eval (L : CellLayout) [DecidableEq L.Datum] (a : RowMaps P L)
    (t : TreeRelationRows.Input L) (w : Tensor P) (h : a.Matches t w) (ρ : L.RelIndex) (d : L.Datum) :
    (rowMap L a d ρ).eval w = TreeRelationRows.finiteRelationRow L t ρ d := by
  have nonAxis : a.axis = false ↔ L.box.r₁ ≠ 0 := by
    show a.axis = false ↔ ¬ L.box.r₁ = 0
    rw [← h.axis]
    cases a.axis <;> decide
  rcases ρ with x | x | x | x | x | x | x | x | s | x
  all_goals simp only [rowMap, nativeZeroMode_eq, TreeRelationRows.finiteRelationRow, Sum.elim_inl, Sum.elim_inr]
  · split_ifs <;> simp [h.radialStiff, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  · split_ifs <;> simp [h.heightStiff, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  · simp [h.radialShift, eval_turning _ _ _ _ _ _ _ _ (h.turn x.1), Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply]
  · simp [Finset.sum_apply, eval_sumFin]
  · cases L.zeroMode <;> simp
  · simp only [h.axis]
    split_ifs <;> simp [h.radialBoundary, h.radialDerivative, h.radialMoment,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  · simp [h.heightBoundary, h.heightDerivative, h.heightMoment,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  · cases L.zeroMode
    · simp
    simp only [nonAxis]
    split_ifs <;> simp [h.axisBoundary, h.axisStiff, h.axisMoment, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
  · cases L.zeroMode
    · simp
    simp only [h.radial, dite_eq_left (show 0 < L.degSide + 2 by omega)]
    split_ifs <;> simp [h.faceLevel,h.faceCoef,Arithmetic.scalar,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · simp only [h.axis]
    split_ifs <;> simp [CMap.eval_sum, List.map_map, Function.comp_def, Finset.sum_map_toList, h.facePair,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]

private def singletonMatrix (i j : Fin r) : TensorMap [R0,R0] [CMat r r] :=
  tensorMap [re,im] =>
    letTensor a : CMat r r := ∑ᵀ (u,v) over [re,im] =>
      Expr.pair re im * δ[u,.integer i.val] * δ[v,.integer j.val];
    yieldTensors [a]

private def zeroMatrix : TensorMap [P] [CMat r r] :=
  tensorMap [_w] =>
    letTensor a : CMat r r := ∑ᵀ (_u,_v) over [] => 0;
    yieldTensors [a]

private def addMatrix : TensorMap [CMat r r, CMat r r] [CMat r r] :=
  tensorMap [A,B] =>
    letTensor a : CMat r r := ∑ᵀ (u,v) over [A[u,v] as x,B[u,v] as y] => x + y;
    yieldTensors [a]

private def squareValue (f : TensorMap [P] [CMat r r]) (w : Tensor P) : Tensor (CMat r r) :=
  (f.eval (.cons w .nil)).get .here

private theorem matrix_tuple (f : TensorMap [P] [CMat r r]) (w : Tensor P) :
    f.eval (.cons w .nil) = .cons (squareValue f w) .nil := by
  unfold squareValue
  cases f.eval (.cons w .nil) with
  | cons x tail => cases tail; rfl

private theorem singleton_eval (i j : Fin r) (a : CMap P) (w : Tensor P) (o : Coord [r,r]) :
    squareValue ((a.1.pairMaps a.2).pipeMaps (singletonMatrix i j)) w o =
      if rowAxis o = i ∧ colAxis o = j then a.eval w else 0 := by
  unfold squareValue
  rw [pipeMaps_eval, pairMaps_eval, scalarAt_eval, scalarAt_eval]
  change (∑ _ : Coord [], ∑ _ : Coord [],
    a.eval w * complexGate (rowAxis o) i * complexGate (colAxis o) j) = _
  simp only [sum_scalar, complexGate_eq]
  by_cases e : rowAxis o = i <;> by_cases f : colAxis o = j <;> simp [e,f]

private theorem addMatrix_value (A B : Tensor (CMat r r)) (o : Coord [r,r]) :
    (addMatrix.eval (.cons A (.cons B .nil))).get .here o = A o + B o := by
  let i := rowAxis o
  let j := colAxis o
  change (∑ u : Coord [r,r], ∑ v : Coord [r,r],
    (A u + B v) * complexGate i (rowAxis u) * complexGate j (colAxis u) *
      complexGate i (rowAxis v) * complexGate j (colAxis v)) = _
  simp_rw [sumMatrix]
  change (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r,
    (A (pairCoord a b) + B (pairCoord c d)) * complexGate i a * complexGate j b *
      complexGate i c * complexGate j d) = _
  have coord : pairCoord i j = o := by
    funext f
    exact Fin.cases rfl (Fin.cases rfl (fun d => Fin.elim0 d)) f
  simp [complexGate_eq, mul_ite, coord]

private def sumMatrices (fs : List (TensorMap [P] [CMat r r])) : TensorMap [P] [CMat r r] :=
  fs.foldr (fun a b => (a.pairMaps b).pipeMaps addMatrix) zeroMatrix

private theorem sumMatrices_value (fs : List (TensorMap [P] [CMat r r])) (w : Tensor P) (o : Coord [r,r]) :
    squareValue (sumMatrices fs) w o = (fs.map (fun f => squareValue f w o)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change squareValue ((f.pairMaps (sumMatrices fs)).pipeMaps addMatrix) w o = _
    conv_lhs =>
      unfold squareValue
      rw [pipeMaps_eval,pairMaps_eval,matrix_tuple f w,matrix_tuple (sumMatrices fs) w]
    change (addMatrix.eval (.cons (squareValue f w) (.cons (squareValue (sumMatrices fs) w) .nil))).get .here o = _
    rw [addMatrix_value, ih, List.map_cons, List.sum_cons]

private def nativeDatumDecidable (L : CellLayout) : DecidableEq L.Datum := by
  unfold CellLayout.Datum CellDatum
  infer_instance

/-- Emit the actual selected block in native row and solved-column order. -/
def RowMaps.blockMap {L : CellLayout} (a : RowMaps P L)
    (selection : CellParam.Selection L count) : TensorMap [P] [CMat count count] :=
  letI := nativeDatumDecidable L
  sumMatrices <| List.ofFn fun i : Fin count =>
    sumMatrices <| List.ofFn fun j : Fin count =>
      let x := rowMap L a (selection.solved j) (selection.selection i)
      (x.1.pairMaps x.2).pipeMaps (singletonMatrix i j)

theorem RowMaps.blockMap_eq {L : CellLayout} (a : RowMaps P L)
    (selection : CellParam.Selection L count) (t : TreeRelationRows.Input L) (w : Tensor P)
    (h : a.Matches t w) (hK : IsCellBox L.box) (hS : ∀ s, IsFaceSegment (L.segment s))
    (checked : t.Matches) :
    ((a.blockMap selection).eval (.cons w .nil)).get .here = selection.blockTensor := by
  letI := nativeDatumDecidable L
  funext o
  change squareValue (a.blockMap selection) w o = _
  simp only [RowMaps.blockMap, sumMatrices_value, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, singleton_eval]
  have inner (i : Fin count) :
      (∑ j : Fin count, if rowAxis o = i ∧ colAxis o = j then
        (rowMap L a (selection.solved j) (selection.selection i)).eval w else 0) =
      if rowAxis o = i then (rowMap L a (selection.solved (colAxis o)) (selection.selection i)).eval w else 0 := by
    by_cases hi : rowAxis o = i <;> simp [hi]
  simp_rw [inner]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [rowMap_eval _ _ _ _ h, TreeRelationRows.finiteRelationRow_eq _ _ hK hS checked]
  rfl

end
end AlpogeBuckmaster.Translation.CellReductionPivot
