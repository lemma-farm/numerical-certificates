import Translation.AssemblyGammaNativeTensor
import Translation.AssemblyRowFunctionalNativeBand
import Certificate.AssemblyPotentialNativeLocal

namespace AlpogeBuckmaster.Translation.AssemblyPotential.WaveProgram

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell
open AssemblyRows.NativeBand (CoefficientTable tableCoeff)
open TreeCandidate.Program (read read_pipeMaps)
open CellReductionCredit
open CellReductionPivot (binary power finiteSum Arithmetic)

noncomputable section

abbrev Column (P : TensorTy) (d : ℕ) := TensorMap [P] [CoefficientTable d]

private def normSum (a : Column P d) : ScalarMap P :=
  a.pipeMaps (tensorMap [x] =>
    letTensor out : R0 := ∑ᵀ over [x[i,j] as z] => Expr.sqrt (z.re ^ 2 + z.im ^ 2);
    yieldTensors [out])

private theorem normSum_at (a : Column P d) (w : Tensor P) :
    scalarAt (normSum a) w = ∑ i, ∑ j, ‖tableCoeff (read a w) i j‖ := by
  change read (normSum a) w scalarCoord = _
  rw [normSum,read_pipeMaps]
  change (∑ o : Coord [d+1,d+1], Real.sqrt ((read a w o).re ^ 2 + (read a w o).im ^ 2)) = _
  simp only [Complex.norm_def,Complex.normSq_apply,sq,sumMatrix,tableCoeff]

private def normSqSum (a : Column P d) : ScalarMap P :=
  a.pipeMaps (tensorMap [x] =>
    letTensor out : R0 := ∑ᵀ over [x[i,j] as z] => z.re ^ 2 + z.im ^ 2;
    yieldTensors [out])

private theorem normSqSum_at (a : Column P d) (w : Tensor P) :
    scalarAt (normSqSum a) w = ∑ i, ∑ j, ‖tableCoeff (read a w) i j‖ ^ 2 := by
  change read (normSqSum a) w scalarCoord = _
  rw [normSqSum,read_pipeMaps]
  change (∑ o : Coord [d+1,d+1], ((read a w o).re ^ 2 + (read a w o).im ^ 2)) = _
  simp only [Complex.sq_norm, Complex.normSq_apply, sumMatrix, tableCoeff]
  simp only [sq]

private def minus (a b : Column P d) : Column P d :=
  (a.pairMaps b).pipeMaps (AssemblyGamma.NativeTensor.combine true)

private def trace (a : Fin 3 → Column P d) : Column P d :=
  AssemblyGamma.NativeTensor.sum (List.ofFn a)

private def equalIndicator (a b : ScalarMap P) : ScalarMap P :=
  let diff := binary .sub a b
  binary .sub (constant 1) (binary .div diff diff)

structure Operands (P : TensorTy) (n : ℕ) where
  degree : Fin n → ℕ
  strain : ∀ K, (ℤ × ℤ) → Fin 3 → Fin 3 → Column P (degree K)
  grad : ∀ K, (ℤ × ℤ) → Fin 3 → Fin 3 → Column P (degree K)
  strainLabels : Fin n → Finset (ℤ × ℤ)
  groups : Fin n → ℕ
  harmonics : ∀ K, Fin (groups K) → Finset (ℤ × ℤ)
  shift : ∀ K, Fin (groups K) → ℤ
  group : ∀ K, Fin (groups K) → Fin 6 → ScalarMap P

variable (s : Operands P n)

def Operands.majorant (K : Fin n) (g : Fin (s.groups K)) (gradient : Bool) : ScalarMap P :=
  let modes := ((s.harmonics K g).image Prod.fst).toList
  finiteSum (List.ofFn fun a : Fin 3 => finiteSum (List.ofFn fun b : Fin 3 =>
    power (finiteSum (modes.map fun m =>
      let ι := (m, s.shift K g)
      if gradient then normSum (s.grad K ι a b)
      else binary .div (binary .add (normSum (s.strain K ι a b)) (normSum (s.strain K ι b a))) (constant 2))) 2))

def Operands.traceRegion (K : Fin n) (g : Fin (s.groups K)) (ι : ℤ × ℤ) : Region P [R0] :=
  weak (binary .mul (equalIndicator (s.group K g 4) (sqrtRatMap 7 2))
    (normSqSum (trace fun i => s.grad K ι i i))) (constant 0)

def Operands.symmetryRegion (K : Fin n) (ι : ℤ × ℤ) (i j : Fin 3) : Region P [R0] :=
  weak (normSqSum (minus (s.strain K ι i j) (s.strain K ι j i))) (constant 0)

def Operands.groupRegions (K : Fin n) (g : Fin (s.groups K)) : List (Region P [R0]) :=
  [weak (s.majorant K g false) (power (s.group K g 0) 2),
   weak (s.majorant K g true) (power (s.group K g 1) 2)] ++
  (s.harmonics K g).toList.map (fun ι => flag (decide (ι.2 = s.shift K g))) ++
  ((s.harmonics K g).image Prod.fst).toList.flatMap fun m =>
    [s.traceRegion K g (m, s.shift K g), s.traceRegion K g (labelFlip (m, s.shift K g))]

def Operands.cellRegions (K : Fin n) : List (Region P [R0]) :=
  ((List.finRange (s.groups K)).flatMap (s.groupRegions K)) ++
  (s.strainLabels K).toList.flatMap fun ι =>
    (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => s.symmetryRegion K ι i j

def Operands.regions : List (Region P [R0]) := (List.finRange n).flatMap s.cellRegions

def Operands.certificate : Certificate P [R0] := CellReductionCredit.scalarCertificate s.regions

end
end AlpogeBuckmaster.Translation.AssemblyPotential.WaveProgram
