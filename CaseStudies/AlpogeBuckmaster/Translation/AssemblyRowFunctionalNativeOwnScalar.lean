import Certificate.AssemblyRowFunctionalNativeOwnScalar
import Translation.CellReductionPivotArithmetic
import Translation.TreeCandidateProgramTools
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates ComplexNode CellPolynomials TreeCandidate.Program
open CellReductionCredit (ScalarMap scalarAt scalarCoord scalarAt_eval constant)
open ComplexNode.CoordinateEvaluation (gate gate_cast)
noncomputable section

abbrev RowComplexMap (P : TensorTy) := Values P C0

def rowComplexAt (f : RowComplexMap P) (w : Tensor P) : ℂ := read f w scalarCoord

theorem rowComplexAt_eval (f : RowComplexMap P) (w : Tensor P) :
    f.eval (.cons w .nil) = .cons (fun _ => rowComplexAt f w) .nil := by
  rw [readTuple]
  congr 1
  funext o
  exact congrArg (read f w) (funext fun i => i.elim0)

def rowCoefficientMap (f : Values P (CMat m n)) (i : Fin m) (j : Fin n) : RowComplexMap P :=
  f.pipeMaps (rowCoefficient i j)

@[simp] theorem rowCoefficientMap_eval (f : Values P (CMat m n)) (w : Tensor P)
    (i : Fin m) (j : Fin n) : rowComplexAt (rowCoefficientMap f i j) w = read f w (pairCoord i j) := by
  let a := read f w
  simp only [rowComplexAt, rowCoefficientMap, read_pipeMaps]
  change (∑ o : Coord [m,n], (gate (o 0) i : ℂ) * (gate (o 1) j : ℂ) * a o) = _
  rw [sumMatrix]
  change (∑ u : Fin m, ∑ v : Fin n, (gate u i : ℂ) * (gate v j : ℂ) * a (pairCoord u v)) = _
  simp [gate_cast, ite_mul, a]

def rowPairMap (r i : ScalarMap P) : RowComplexMap P :=
  (r.pairMaps i).pipeMaps rowComplexPair

@[simp] theorem rowPairMap_eval (r i : ScalarMap P) (w : Tensor P) :
    rowComplexAt (rowPairMap r i) w = ⟨scalarAt r w, scalarAt i w⟩ := by
  unfold rowComplexAt rowPairMap TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, scalarAt_eval, scalarAt_eval]
  change (∑ _ : Coord [], ∑ _ : Coord [], (⟨scalarAt r w, scalarAt i w⟩ : ℂ)) = _
  simp [Coord]

def rowRealMap (r : ScalarMap P) : RowComplexMap P := rowPairMap r (constant 0)

@[simp] theorem rowRealMap_eval (r : ScalarMap P) (w : Tensor P) :
    rowComplexAt (rowRealMap r) w = (scalarAt r w : ℂ) := by
  simp [rowRealMap]
  rfl

def rowComponentMap (imaginary : Bool) (z : RowComplexMap P) : ScalarMap P :=
  z.pipeMaps (rowComplexComponent imaginary)

@[simp] theorem rowComponentMap_eval (imaginary : Bool) (z : RowComplexMap P) (w : Tensor P) :
    scalarAt (rowComponentMap imaginary z) w =
      if imaginary then (rowComplexAt z w).im else (rowComplexAt z w).re := by
  unfold rowComponentMap scalarAt
  rw [TensorMap.pipeMaps_eval, rowComplexAt_eval]
  cases imaginary
  · change (∑ _ : Coord [], (rowComplexAt z w).re) = _
    simp [Coord]
  · change (∑ _ : Coord [], (rowComplexAt z w).im) = _
    simp [Coord]

def rowConjugateMap (z : RowComplexMap P) : RowComplexMap P := z.pipeMaps rowConjugate

@[simp] theorem rowConjugateMap_eval (z : RowComplexMap P) (w : Tensor P) :
    rowComplexAt (rowConjugateMap z) w = starRingEnd ℂ (rowComplexAt z w) := by
  unfold rowConjugateMap rowComplexAt TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval, rowComplexAt_eval]
  change (∑ _ : Coord [], (⟨(rowComplexAt z w).re, -(rowComplexAt z w).im⟩ : ℂ)) = _
  simp [Coord]
  exact Complex.ext rfl rfl

def rowBinaryMap (product : Bool) (x y : RowComplexMap P) : RowComplexMap P :=
  (x.pairMaps y).pipeMaps (rowComplexBinary product)

private theorem rowComplexBinary_eval (product : Bool) (x y : ℂ) (o : Coord []) :
    ((rowComplexBinary product).eval (.cons (fun _ => x) (.cons (fun _ => y) .nil))).get .here o =
      if product then x * y else x + y := by
  have eval (product : Bool) :
      ((rowComplexBinary product).eval (.cons (fun _ => x) (.cons (fun _ => y) .nil))).get .here o =
        ∑ _ : Coord [], ∑ _ : Coord [], if product then x * y else x + y := by
    cases product <;> rfl
  rw [eval]
  simp [Coord]

@[simp] theorem rowBinaryMap_eval (product : Bool) (x y : RowComplexMap P) (w : Tensor P) :
    rowComplexAt (rowBinaryMap product x y) w =
      if product then rowComplexAt x w * rowComplexAt y w else rowComplexAt x w + rowComplexAt y w := by
  conv_lhs => unfold rowComplexAt rowBinaryMap TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, rowComplexAt_eval, rowComplexAt_eval]
  exact rowComplexBinary_eval _ _ _ _

abbrev rowAddMap (x y : RowComplexMap P) := rowBinaryMap false x y
abbrev rowMulMap (x y : RowComplexMap P) := rowBinaryMap true x y

def rowFiniteSum (terms : List (RowComplexMap P)) : RowComplexMap P :=
  terms.foldr rowAddMap (rowRealMap (constant 0))

@[simp] theorem rowFiniteSum_eval (terms : List (RowComplexMap P)) (w : Tensor P) :
    rowComplexAt (rowFiniteSum terms) w = (terms.map (rowComplexAt · w)).sum := by
  induction terms with
  | nil => simp [rowFiniteSum]
  | cons a terms ih =>
    change rowComplexAt (rowAddMap a (rowFiniteSum terms)) w = _
    simp [ih]

end
end AlpogeBuckmaster.Translation.AssemblyRows
