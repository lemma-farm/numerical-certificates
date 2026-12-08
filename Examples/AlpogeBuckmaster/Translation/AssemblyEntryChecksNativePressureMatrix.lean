import Translation.AssemblyEntryChecksNativeBlockSources

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyBlindness
open CellCalculusRecord (FiniteLayout)
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open TreeCandidate.Packed (complexMatrix)

noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} (L : Axes D R)

/-- Project the pressure rows and columns of the two kept forms and the port form,
in that order. -/
def pressureMatrixView (block : Values P (CVec (width L)))
    (coupling : AssemblyCouplingPacked.Layout P L) (K : Fin D.mesh.count) (f : Fin 6) :
    Values P (CMat (Fintype.card (PressureDatum D R K)) (L.cell K).vars) :=
  let q := Fintype.equivFin (PressureDatum D R K)
  let b i := L.var K (pressureCoord D R (q.symm i))
  let right := f.val % 2 == 1
  if f.val < 4 then
    pressureSliceView L K b (complexMatrix (blockFieldOffset L K (f.val / 2))) block right
  else
    pressureSliceView L K b (complexMatrix (coupling.offset K 1)) (coupling.data K) right

theorem pressureMatrixView_eval {T : TreeEntry D R}
    (block : Values P (CVec (width L))) (c : ∀ K, Codes (L.cell K))
    (s : PackedSeeds P L T) (w : Tensor P) (K : Fin D.mesh.count) (f : Fin 6) :
    TreeCandidate.Program.read (pressureMatrixView L block s.coupling K f) w =
      let entries := decodeEntries L (tables L c block w) (s.decode w)
      let b := entries.assembly.blocks K
      let q := Fintype.equivFin (PressureDatum D R K)
      let matrix := ![b.potentialKept, b.pairingKept, (entries.coupling.potential K).portForm]
        ⟨f.val / 2, by omega⟩
      fun o => let d := pressureCoord D R (q.symm (o 0))
               let j := (L.var K).symm (o 1)
               if f.val % 2 == 1 then matrix j d else matrix d j := by
  fin_cases f <;>
    exact pressureSliceView_eval L K (Fintype.equivFin (PressureDatum D R K)) _ _ _ w

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D' : CellLayerData k C e m) (same : l.toLayout.mesh w = D'.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)
local notation "D₀" => l.withCharges w D' same
local notation "R₀" => l.decodeWithPins w D' same
local notation "A" => p.axes l w D' same

theorem packedPressureMatrixView_eval {T : TreeEntry D₀ R₀}
    (s : PackedSeeds P A T) (K : Fin D'.mesh.count) (f : Fin 6) :
    TreeCandidate.Program.read (pressureMatrixView A (packedBlockView l w D' same v) s.coupling K f) w =
      let entries := decodeEntries A (v.blockTables l w D' same) (s.decode w)
      let b := entries.assembly.blocks K
      let q := Fintype.equivFin (PressureDatum D₀ R₀ K)
      let matrix := ![b.potentialKept, b.pairingKept, (entries.coupling.potential K).portForm]
        ⟨f.val / 2, by omega⟩
      fun o => let d := pressureCoord D₀ R₀ (q.symm (o 0))
               let j := ((A).var K).symm (o 1)
               if f.val % 2 == 1 then matrix j d else matrix d j :=
  pressureMatrixView_eval A _ (fun J => v.codes (J.cast (congrArg CellMesh.count same).symm)) s w K f

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
