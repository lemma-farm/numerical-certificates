import Translation.AssemblyGammaNativeLowBasisMap
import Translation.AssemblyRowFunctionalNativeBand
import Translation.CellReductionCreditDatumAxes

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
open NumericalCertificates
open Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open Breakdown.CellCert.CellFormula (CellDatum)
open AssemblyGamma
open AssemblyRows (rowComplexAt rowRealMap)
open CellReductionCredit (constant DatumAxes)
open TreeCandidate.Program (Values read)
open CellCalculusRecord.FiniteLayout (basisDegree)
open private basisProduct from Translation.AssemblyGammaNativeLowBasisMap
open private skeletonRow from Translation.CellCalculusRecordCore
noncomputable section

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

private def velocityDatum (ax : DatumAxes) (d : ax.Datum) : Option (Fin 3 × ℕ × ℕ) :=
  match d with
  | .inr (.inl q) => some (q.2.1, q.2.2.1.val, q.2.2.2.val)
  | _ => none

private def nativeVelocitySlot (l : FiniteLayout P shift k) (K : Fin n) (v : Fin (l.rowCount K)) :
    Option (Label × Fin 3 × ℕ × ℕ) :=
  match (l.cellRow K).symm v with
  | .inl (.inl ⟨tag, d⟩) =>
    (velocityDatum (DatumAxes.ofLayout (CellCalculusLayout.layout shift (skeletonRow shift) K tag.val))
      d).map (fun q => (tag.val, q))
  | _ => none

abbrev Basis (P : TensorTy) (d : ℕ) := Values P (EnergyLeaf.BasisCoefficients d)

private def lowVelocityColumn (l : FiniteLayout P shift k) (K : Fin n) (ι : Label)
    (a : Fin 3) (v : Fin (l.rowCount K)) (radial height : Basis P (basisDegree shift K)) :
    Values P (AssemblyRows.NativeBand.CoefficientTable (basisDegree shift K)) :=
  NativeTensor.tabulate fun o =>
    match nativeVelocitySlot l K v with
    | none => rowRealMap (constant 0)
    | some (label, slot, i, j) =>
      if hi : i < basisDegree shift K + 1 then
        if hj : j < basisDegree shift K + 1 then
          if label = ι ∧ slot = a ∧ (o 0).val ≤ i ∧ (o 1).val ≤ j then
            basisProduct radial height ⟨i, hi⟩ ⟨j, hj⟩ (o 0) (o 1)
          else rowRealMap (constant 0)
        else rowRealMap (constant 0)
      else rowRealMap (constant 0)

/-- Emit one physical coefficient column for a native variable and one of the
twelve profile slots. The gradient branch reuses the compiled gamma basis. -/
def lowProfileColumn (l : FiniteLayout P shift k) (K : Fin n) (ι : Label)
    (j : Fin 12) (v : Fin (l.rowCount K)) (radial height : Basis P (basisDegree shift K)) :
    Values P (AssemblyRows.NativeBand.CoefficientTable (basisDegree shift K)) :=
  if h : j.val < 9 then
    NativeTensor.tabulate fun o => NativeTensor.entry (lowBasisMap l K ι radial height)
      (PlaneJoins.coeffCoord ⟨j.val,h⟩ v (o 0) (o 1))
  else lowVelocityColumn l K ι ⟨j.val - 9, by omega⟩ v radial height


end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
