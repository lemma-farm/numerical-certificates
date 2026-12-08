import Translation.AssemblyGammaNativePin
import Translation.AssemblyGammaNativeColumnSlices
import Translation.AssemblyGammaNativePinAffine
import Translation.AssemblyEliminationBandProjection

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis CellPolynomials
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyElimination
open AssemblyRows (rowRealMap rowMulMap rowComplexAt)
open CellReductionCredit (ScalarMap constant scalarAt)
open CellReductionPivot (binary)
noncomputable section

set_option maxHeartbeats 350000
set_option maxRecDepth 2500
set_option hygiene false
set_option quotPrecheck false

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

def nativeWeightSlot (l : FiniteLayout P shift k) (K : Fin n) (i : Fin (l.rowCount K)) :
    Option (Weight k) :=
  match (l.cellRow K).symm i with
  | .inl _ => none
  | .inr g => some g

def weightValue : Weight k → ℤ
  | .inl _ => 1
  | .inr _ => 2

def weightFor (l : FiniteLayout P shift k) (K : Fin n) (g : Weight k) : Fin (l.rowCount K) :=
  l.cellRow K (.inr g)

def scalePoly (a : ScalarMap P) (f : Values P (PolyTensor d)) : Values P (PolyTensor d) :=
  NativeTensor.tabulate (fun o => rowMulMap (rowRealMap a) (NativeTensor.entry f o))

def padPoly (d e : ℕ) (f : Values P (PolyTensor d)) : Values P (PolyTensor e) :=
  f.pipeMaps (InstanceDataPins.pad d e)

def nativeSource (l : FiniteLayout P shift k) (K : Fin n) (ι : Label)
    (v : Fin (l.rowCount K)) (j : Fin 12) : Values P (PolyTensor l.pairDegree) :=
  if hj : j.val < 9 then
    match nativeWeightSlot l K v with
    | none => NativeTensor.zero
    | some g => scalePoly (binary .div (constant (weightValue g)) (constant 2))
      (profileSlice l K ι ⟨j.val,hj⟩ g)
  else NativeTensor.zero

def physicalBandView (l : FiniteLayout P shift k) {p : CellPlan n} (v : p.Inputs P l.rowCount k)
    (K : Fin n) (ι : Label) (i : Fin (l.rowCount K)) (j : Fin 12) : Values P (PolyTensor (p.degree K)) :=
  ((p.bandSourceView v K .pairing ι i j).pairMaps (l.toLayout.endpoints K)).pipeMaps
    (referenceToPhysical (p.degree K))

def nativeSourceResidual (l : FiniteLayout P shift k) {p : CellPlan n} (v : p.Inputs P l.rowCount k)
    (K : Fin n) (ι : Label) (i : Fin (l.rowCount K)) (j : Fin 12) :
    Values P (PolyTensor (max (p.degree K) l.pairDegree)) :=
  ((padPoly _ _ (physicalBandView l v K ι i j)).pairMaps (padPoly _ _ (nativeSource l K ι i j))).pipeMaps
    (NativeTensor.combine true)

end
end AlpogeBuckmaster.Translation.AssemblyGamma
