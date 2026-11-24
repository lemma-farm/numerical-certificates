import Translation.AssemblyGammaNativeTensor
import Translation.AssemblyGammaNativeProjection
import Translation.CellReductionPivotArithmetic

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyElimination Matrix
open AssemblyRows (rowRealMap rowMulMap rowComplexAt)
open CellReductionCredit (constant scalarAt)
open CellReductionPivot (binary entry)
open CellCalculusRecord.FiniteLayout (basisDegree)
noncomputable section
set_option maxRecDepth 2600
set_option maxHeartbeats 1000000
set_option hygiene false
set_option quotPrecheck false

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

private def strainIndex (l : FiniteLayout P shift k) (K : Fin n) (v : Fin (l.rowCount K)) :
    Option (Label × Grad × ℕ × ℕ) :=
  ((l.cellRow K).symm v).elim
    (fun x => x.elim (fun z => z.2.elim
      (fun q => some (z.1.val, (q.2.1,q.2.2.1), q.2.2.2.1.val, q.2.2.2.2.val))
      (fun _ => none)) (fun _ => none))
    (fun _ => none)

private def basisProduct (radial height : Values P (EnergyLeaf.BasisCoefficients degree))
    (r z a b : Fin (degree+1)) : AssemblyRows.RowComplexMap P :=
  rowRealMap (binary .mul (entry radial r a) (entry height z b))

def lowBasisMap (l : FiniteLayout P shift k) (K : Fin n) (ι : Label)
    (radial height : Values P (EnergyLeaf.BasisCoefficients (basisDegree shift K))) :
    Values P (PolyColumns 9 (l.rowCount K) (basisDegree shift K)) :=
  NativeTensor.tabulate fun o =>
    match strainIndex l K (o 1) with
    | none => rowRealMap (constant 0)
    | some (label, c, j, t) =>
      if hr : j < basisDegree shift K + 1 then
        if hz : t < basisDegree shift K + 1 then
          if label = ι ∧ c = finProdFinEquiv.symm (o 0) ∧ (o 2).val ≤ j ∧ (o 3).val ≤ t then
            basisProduct radial height ⟨j,hr⟩ ⟨t,hz⟩ (o 2) (o 3)
          else rowRealMap (constant 0)
        else rowRealMap (constant 0)
      else rowRealMap (constant 0)

end
end AlpogeBuckmaster.Translation.AssemblyGamma
