import Translation.AssemblyPotentialNativeProfileProgram
import Translation.AssemblyPotentialNativeDensityColumns

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellFormula
open AssemblyRows NativeBand TreeCandidate.Program Matrix
open AssemblyGamma hiding conjugate
open CellReductionCredit (ScalarMap scalarAt constant)
open private curlMatrix from Translation.AssemblyPotentialNativeDensityColumns
open private conjugateColumn from Translation.AssemblyPotentialNativeProfileProgram
noncomputable section

private theorem conjugateColumn_poly (f : Column P d) (w : Tensor P) :
    columnPoly (conjugateColumn f) w = AssemblyGamma.conjugate (columnPoly f w) := by
  unfold columnPoly physical AssemblyGamma.conjugate
  simp only [map_sum,map_mul,MvPolynomial.map_C,monomial,map_pow,MvPolynomial.map_X]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 2
  rw [tableCoeff, conjugateColumn, NativeTensor.tabulate_eval]
  rw [rowConjugateMap_eval]
  exact congrArg (starRingEnd ℂ) (NativeTensor.entry_eval f (pairCoord a b) w)

/-- Compose the finite coefficients of a sesquilinear tensor column. -/
def sesqColumn {I J : Type} [Fintype I] [Fintype J] (F : I → Column P d)
    (M : I → J → Column P e) (G : J → Column P f) : Column P (d+e+f) :=
  sumColumns fun i => sumColumns fun j => mulColumns (mulColumns (conjugateColumn (F i)) (M i j)) (G j)

theorem sesqColumn_poly {I J : Type} [Fintype I] [Fintype J] (F : I → Column P d)
    (M : I → J → Column P e) (G : J → Column P f) (w : Tensor P) :
    columnPoly (sesqColumn F M G) w = ∑ i, ∑ j,
      AssemblyGamma.conjugate (columnPoly (F i) w) * columnPoly (M i j) w * columnPoly (G j) w := by
  simp only [sesqColumn,sumColumns_poly,mulColumns_poly,conjugateColumn_poly]

def squareColumn {I : Type} [Fintype I] (F G : I → Column P d) : Column P (d+d) :=
  sumColumns fun i => mulColumns (conjugateColumn (F i)) (G i)

theorem squareColumn_poly {I : Type} [Fintype I] (F G : I → Column P d) (w : Tensor P) :
    columnPoly (squareColumn F G) w =
      ∑ i, AssemblyGamma.conjugate (columnPoly (F i) w) * columnPoly (G i) w := by
  simp only [squareColumn,sumColumns_poly,mulColumns_poly,conjugateColumn_poly]

private def alternatingMap (i j l : Fin 3) : ScalarMap P :=
  CellReductionPivot.binary .div
    (constant (((i.val : ℤ)-j.val) * ((j.val : ℤ)-l.val) * ((l.val : ℤ)-i.val)))
    (constant 2)

private theorem alternatingMap_eval (i j l : Fin 3) (w : Tensor P) :
    scalarAt (alternatingMap i j l) w = alternatingSymbol i j l := by
  simp [alternatingMap,alternatingSymbol,CellReductionPivot.Arithmetic.scalar]

private def gradIndex (ab : Fin 3 × Fin 3) : Fin 12 := ⟨3*ab.1.val+ab.2.val, by omega⟩
private def velIndex (i : Fin 3) : Fin 12 := ⟨9+i.val, by omega⟩

private def curlColumn (F : Fin 12 → Column P d) (i : Fin 3) : Column P d :=
  sumColumns fun ab : Fin 3 × Fin 3 =>
    scaleColumn (rowRealMap (alternatingMap i ab.2 ab.1)) (F (gradIndex ab))

private theorem curlColumn_poly (F : Fin 12 → Column P d) (w : Tensor P) (i : Fin 3) :
    columnPoly (curlColumn F i) w = curlColumns (V := Unit) (fun j _ => columnPoly (F j) w) i () := by
  simp only [curlColumn,sumColumns_poly,scaleColumn_poly,rowRealMap_eval,alternatingMap_eval,
    curlColumns,curlMatrix,Matrix.mul_apply,gradientColumns,gradIndex]

/-- Compile the curl, gradient and velocity budget against two columns of the same profile. -/
def splitColumn (c g v : ScalarMap P) (F G : Fin 12 → Column P d) : Column P (d+d) :=
  addColumns (addColumns
    (scaleColumn (rowRealMap c) (squareColumn (curlColumn F) (curlColumn G)))
    (scaleColumn (rowRealMap g) (squareColumn (F ∘ gradIndex) (G ∘ gradIndex))))
    (scaleColumn (rowRealMap v) (squareColumn (F ∘ velIndex) (G ∘ velIndex)))

theorem splitColumn_poly {V : Type} [Fintype V] (c g v : ScalarMap P)
    (F : Fin 12 → V → Column P d) (w : Tensor P) (i j : V) :
    columnPoly (splitColumn c g v (fun r => F r i) (fun r => F r j)) w =
      splitColumns (scalarAt c w) (scalarAt g w) (scalarAt v w) (fun r u => columnPoly (F r u) w) i j := by
  simp only [splitColumn,addColumns_poly,scaleColumn_poly,rowRealMap_eval,squareColumn_poly,curlColumn_poly,
    splitColumns,polynomialScale,Matrix.add_apply,polynomialSquare,Matrix.mul_apply,polynomialAdjoint,
    curlColumns,curlMatrix,gradientColumns,velocityColumns,gradIndex,velIndex,Function.comp_apply]

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
