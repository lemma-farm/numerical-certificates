import Translation.AssemblyGammaNativeTensor
import Translation.AssemblyGammaNativeProgram
import Translation.AssemblyEliminationPolynomialProgram

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis
open AssemblyCellBlocks AssemblyElimination
open private pairColumnMap_polynomial from Translation.AssemblyGammaNativeProgram
noncomputable section
set_option maxHeartbeats 450000

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

def profileSlice (l : FiniteLayout P shift k) (K : Fin n) (ι : Label) (c : Fin 9) (g : Weight k) :
    Values P (PolyTensor l.pairDegree) :=
  if h : ι ∈ l.pairLabels then
    NativeTensor.tabulate (fun o => NativeTensor.entry (pairColumnMap l K ⟨ι,h⟩)
      (PlaneJoins.coeffCoord c (finSumFinEquiv g) (o 0) (o 1)))
  else NativeTensor.zero

def tensorPolynomial (a : Tensor (PolyTensor d)) : Poly :=
  physical (fun i j => a (pairCoord i j))

theorem tensorPolynomial_zero : tensorPolynomial (d := d) 0 = 0 := by
  simp [tensorPolynomial,physical]

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh

theorem profileSlice_poly (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (ι : Label) (c : Fin 9) (g : Weight k) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    tensorPolynomial (read (profileSlice l K' ι c g) w) =
      (l.profiles w D same).poly K ι g (finProdFinEquiv.symm c) := by
  intro K'
  by_cases h : ι ∈ l.pairLabels
  · unfold profileSlice
    rw [dite_eq_left h]
    have poly := pairColumnMap_polynomial l w same K ⟨ι,h⟩ c (finSumFinEquiv g)
    change polynomialColumns (read (pairColumnMap l K' ⟨ι,h⟩) w) c (finSumFinEquiv g) = _ at poly
    rw [Equiv.symm_apply_apply] at poly
    rw [← poly]
    unfold tensorPolynomial polynomialColumns
    simp only [NativeTensor.tabulate_eval, NativeTensor.entry_eval]
    rfl
  · unfold profileSlice
    rw [dite_eq_right h]
    have z : read (NativeTensor.zero (P := P) (s := [l.pairDegree+1,l.pairDegree+1])) w = 0 :=
      funext (NativeTensor.zero_eval w)
    rw [z, tensorPolynomial_zero]
    have hn : ι ∉ (l.profiles w D same).labels := h
    rw [Profiles.poly, dite_eq_right hn]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
