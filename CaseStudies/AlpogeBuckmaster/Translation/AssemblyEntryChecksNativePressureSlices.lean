import Translation.AssemblyEntryChecksNativeBlockSources
import Translation.AssemblyEntryChecksNativePolynomialSelect

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyBlindness
open CellCalculusRecord (FiniteLayout)
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open private coefficientCoord from Translation.AssemblyCellBlocks

noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} (L : Axes D R)

private theorem selectedCoefficients (a : CellAxes)
    (s : Tensor ⟨.complex,[Fintype.card a.modes,vars,12,degree+1,degree+1]⟩)
    (i : Fin (Fintype.card a.modes)) (b : Fin vars) (j : Fin 12) (u y : Fin (degree+1)) :
    coefficients a s (a.modeIndex.symm i).val b j u y = s (coefficientCoord i b j u y) := by
  rw [coefficients, CellAxes.lookup_of_mem _ _ _ (a.modeIndex.symm i).property]
  exact congrArg (fun h => s (coefficientCoord h b j u y)) (a.modeIndex.apply_symm_apply i)

private def sourceBlock (K : Fin D.mesh.count) (f : Fin 3) :
    Values (CVec total) ⟨.complex,
      [Fintype.card (L.cell K).modes,(L.cell K).vars,12,(L.cell K).degree+1,(L.cell K).degree+1]⟩ :=
  polynomialBlock (blockFieldOffset L K (f.val + 7))

/-- Project a pressure coefficient slice from the potential, pairing, or band-map field. -/
def pressureSourceView (block : Values P (CVec (width L))) (K : Fin D.mesh.count)
    (f : Fin 3) (i : Fin (Fintype.card (L.cell K).modes)) (j : Fin 12)
    (u : Fin ((L.cell K).degree + 1)) :
    Values P (CMat (Fintype.card (PressureDatum D R K)) ((L.cell K).degree + 1)) :=
  let q := Fintype.equivFin (PressureDatum D R K)
  block.pipeMaps (TreeCandidate.Packed.gather ((sourceBlock L K f).pipeMaps (polynomialSlice i j u))
    (fun b => L.var K (pressureCoord D R (q.symm b))) id)

theorem pressureSourceView_eval (block : Values P (CVec (width L)))
    (c : ∀ K, Codes (L.cell K)) (w : Tensor P) (K : Fin D.mesh.count)
    (f : Fin 3) (i : Fin (Fintype.card (L.cell K).modes)) (j : Fin 12)
    (u : Fin ((L.cell K).degree + 1)) :
    TreeCandidate.Program.read (pressureSourceView L block K f i j u) w =
      let b := bandFields L (tables L c block w) K
      let q := Fintype.equivFin (PressureDatum D R K)
      fun o => (![b.potential, b.pairing, b.map] f)
        ((L.cell K).modeIndex.symm i).val (pressureCoord D R (q.symm (o 0))) j u (o 1) := by
  funext o
  let b : Fin (Fintype.card (PressureDatum D R K)) := o 0
  let y : Fin ((L.cell K).degree + 1) := o 1
  have eta : pairCoord b y = o := by
    funext a
    fin_cases a <;> rfl
  rw [← eta, pressureSourceView, read_pipeMaps, TreeCandidate.Packed.gather_read,
    read_pipeMaps, polynomialSlice_read]
  fin_cases f <;> symm <;> exact selectedCoefficients _ _ i _ j u y

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D' : CellLayerData k C e m) (same : l.toLayout.mesh w = D'.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)
local notation "A" => p.axes l w D' same

theorem packedPressureSourceView_eval (K : Fin D'.mesh.count)
    (f : Fin 3) (i : Fin (Fintype.card ((A).cell K).modes)) (j : Fin 12)
    (u : Fin (((A).cell K).degree + 1)) :
    TreeCandidate.Program.read (pressureSourceView A (packedBlockView l w D' same v) K f i j u) w =
      let b := bandFields A (v.blockTables l w D' same) K
      let q := Fintype.equivFin (PressureDatum (l.withCharges w D' same) (l.decodeWithPins w D' same) K)
      fun o => (![b.potential, b.pairing, b.map] f)
        (((A).cell K).modeIndex.symm i).val
        (pressureCoord _ _ (q.symm (o 0))) j u (o 1) :=
  pressureSourceView_eval A _ (fun J => v.codes (J.cast (congrArg CellMesh.count same).symm)) w K f i j u

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
