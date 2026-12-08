import Certificate.EnergyLeafScalarPrograms
import Auxiliary.TreeGaugeKernel
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode CellPolynomials
open TensorMap (pipeMaps_eval pairMaps_eval)
open private gateR gateR_eq from Auxiliary.TreeGaugeKernel
noncomputable section

abbrev zeroCoord : Coord [] := fun i => Fin.elim0 i

def readReal (a : RealMap P) (w : Tensor P) : ℝ := (a.eval (.cons w .nil)).get .here zeroCoord

def readComplex (a : ComplexMap P) (w : Tensor P) : ℂ :=
  (a.eval (.cons w .nil)).get .here zeroCoord

private theorem singleton {t : TensorTy} (a : Tuple Tensor [t]) :
    a = .cons (a.get .here) .nil := by
  cases a with | cons x tail => cases tail; rfl

private theorem sumScalarAt {A : Type} [AddCommMonoid A] (f : Coord [] → A) :
    (∑ o, f o) = f zeroCoord := by
  let _ : Unique (Coord []) := ⟨⟨zeroCoord⟩, fun o => funext fun i => Fin.elim0 i⟩
  exact Fintype.sum_unique f

@[simp] theorem realLiteral_eval (z : ℤ) (w : Tensor P) :
    readReal (realLiteral z) w = (z : ℝ) := rfl

@[simp] theorem realAdd_eval (a b : RealMap P) (w : Tensor P) :
    readReal (realAdd a b) w = readReal a w + readReal b w := by
  simp only [realAdd, readReal, pipeMaps_eval, pairMaps_eval]
  rw [singleton (a.eval (.cons w .nil)), singleton (b.eval (.cons w .nil))]
  change (∑ x : Coord [], ∑ y : Coord [],
    ((a.eval (.cons w .nil)).get .here x + (b.eval (.cons w .nil)).get .here y)) = _
  simp only [sumScalarAt]
  rfl

@[simp] theorem realSub_eval (a b : RealMap P) (w : Tensor P) :
    readReal (realSub a b) w = readReal a w - readReal b w := by
  simp only [realSub, readReal, pipeMaps_eval, pairMaps_eval]
  rw [singleton (a.eval (.cons w .nil)), singleton (b.eval (.cons w .nil))]
  change (∑ x : Coord [], ∑ y : Coord [],
    ((a.eval (.cons w .nil)).get .here x - (b.eval (.cons w .nil)).get .here y)) = _
  simp only [sumScalarAt]
  rfl

@[simp] theorem realMul_eval (a b : RealMap P) (w : Tensor P) :
    readReal (realMul a b) w = readReal a w * readReal b w := by
  simp only [realMul, readReal, pipeMaps_eval, pairMaps_eval]
  rw [singleton (a.eval (.cons w .nil)), singleton (b.eval (.cons w .nil))]
  change (∑ x : Coord [], ∑ y : Coord [],
    ((a.eval (.cons w .nil)).get .here x * (b.eval (.cons w .nil)).get .here y)) = _
  simp only [sumScalarAt]
  rfl

@[simp] theorem realDiv_eval (a b : RealMap P) (w : Tensor P) :
    readReal (realDiv a b) w = readReal a w / readReal b w := by
  simp only [realDiv, readReal, pipeMaps_eval, pairMaps_eval]
  rw [singleton (a.eval (.cons w .nil)), singleton (b.eval (.cons w .nil))]
  change (∑ x : Coord [], ∑ y : Coord [],
    ((a.eval (.cons w .nil)).get .here x / (b.eval (.cons w .nil)).get .here y)) = _
  simp only [sumScalarAt]
  rfl

@[simp] theorem realNeg_eval (a : RealMap P) (w : Tensor P) :
    readReal (realNeg a) w = -readReal a w := by
  simp only [realNeg,readReal,pipeMaps_eval]
  rw [singleton (a.eval _)]
  change (∑ o : Coord [], -(a.eval (.cons w .nil)).get .here o) = _
  rw [sumScalarAt]
  rfl

@[simp] theorem realPow_eval (a : RealMap P) (n : ℕ) (w : Tensor P) :
    readReal (realPow a n) w = readReal a w ^ n := by
  simp only [realPow,readReal,pipeMaps_eval]
  rw [singleton (a.eval _)]
  change (∑ o : Coord [], ((a.eval (.cons w .nil)).get .here o) ^ n) = _
  rw [sumScalarAt]
  rfl

@[simp] theorem realZeroFlag_eval (a : RealMap P) (w : Tensor P) :
    readReal (realZeroFlag a) w = if readReal a w = 0 then 1 else 0 := by
  have he : readReal (realZeroFlag a) w = 1 - readReal a w / readReal a w := by
    simp only [realZeroFlag,readReal,pipeMaps_eval]
    rw [singleton (a.eval _)]
    change (∑ o : Coord [], (1 - (a.eval (.cons w .nil)).get .here o /
      (a.eval (.cons w .nil)).get .here o)) = _
    rw [sumScalarAt]
    rfl
  rw [he]
  split <;> simp_all

@[simp] theorem complexLiteral_eval (re im : ℤ) (w : Tensor P) :
    readComplex (complexLiteral re im) w = ⟨(re : ℝ), (im : ℝ)⟩ := rfl

@[simp] theorem complexAdd_eval (a b : ComplexMap P) (w : Tensor P) :
    readComplex (complexAdd a b) w = readComplex a w + readComplex b w := by
  simp only [complexAdd, readComplex, pipeMaps_eval, pairMaps_eval]
  rw [singleton (a.eval (.cons w .nil)), singleton (b.eval (.cons w .nil))]
  change (∑ x : Coord [], ∑ y : Coord [],
    ((a.eval (.cons w .nil)).get .here x + (b.eval (.cons w .nil)).get .here y)) = _
  simp only [sumScalarAt]
  rfl

@[simp] theorem complexSub_eval (a b : ComplexMap P) (w : Tensor P) :
    readComplex (complexSub a b) w = readComplex a w - readComplex b w := by
  simp only [complexSub, readComplex, pipeMaps_eval, pairMaps_eval]
  rw [singleton (a.eval (.cons w .nil)), singleton (b.eval (.cons w .nil))]
  change (∑ x : Coord [], ∑ y : Coord [],
    ((a.eval (.cons w .nil)).get .here x - (b.eval (.cons w .nil)).get .here y)) = _
  simp only [sumScalarAt]
  rfl

@[simp] theorem complexMul_eval (a b : ComplexMap P) (w : Tensor P) :
    readComplex (complexMul a b) w = readComplex a w * readComplex b w := by
  simp only [complexMul, readComplex, pipeMaps_eval, pairMaps_eval]
  rw [singleton (a.eval (.cons w .nil)), singleton (b.eval (.cons w .nil))]
  change (∑ x : Coord [], ∑ y : Coord [],
    ((a.eval (.cons w .nil)).get .here x * (b.eval (.cons w .nil)).get .here y)) = _
  simp only [sumScalarAt]
  rfl

@[simp] theorem complexConj_eval (a : ComplexMap P) (w : Tensor P) :
    readComplex (complexConj a) w = starRingEnd ℂ (readComplex a w) := by
  simp only [complexConj,readComplex,pipeMaps_eval]
  rw [singleton (a.eval _)]
  change (∑ o : Coord [], starRingEnd ℂ ((a.eval (.cons w .nil)).get .here o)) = _
  rw [sumScalarAt]
  rfl

@[simp] theorem realToComplex_eval (a : RealMap P) (w : Tensor P) :
    readComplex (realToComplex a) w = (readReal a w : ℂ) := by
  simp only [realToComplex,readComplex,readReal,pipeMaps_eval]
  rw [singleton (a.eval _)]
  change (∑ o : Coord [], ((a.eval (.cons w .nil)).get .here o : ℂ)) = _
  rw [sumScalarAt]
  rfl

@[simp] theorem realSum_eval (xs : List (RealMap P)) (w : Tensor P) :
    readReal (realSum xs) w = (xs.map fun f => readReal f w).sum := by
  induction xs <;> simp_all [realSum]

@[simp] theorem complexSum_eval (xs : List (ComplexMap P)) (w : Tensor P) :
    readComplex (complexSum xs) w = (xs.map fun f => readComplex f w).sum := by
  induction xs with
  | nil =>
    change readComplex (complexLiteral 0 0) w = 0
    rw [complexLiteral_eval]
    apply Complex.ext <;> simp
  | cons a rest ih =>
    change readComplex (complexAdd a (complexSum rest)) w =
      readComplex a w + (rest.map fun f => readComplex f w).sum
    rw [complexAdd_eval, ih]

theorem realEntry_eval (w : Tensor (Mat n m)) (i : Fin n) (j : Fin m) :
    readReal (realEntry i j) w = w (pairCoord i j) := by
  change (∑ o : Coord [n,m], gateR (o 0) i * gateR (o 1) j * w o) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin n, ∑ y : Fin m, gateR x i * gateR y j * w (pairCoord x y)) = _
  simp [gateR_eq, ite_mul]

end
end AlpogeBuckmaster.Translation.EnergyLeaf
