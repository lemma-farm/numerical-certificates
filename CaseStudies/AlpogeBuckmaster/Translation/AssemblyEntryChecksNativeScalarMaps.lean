import Translation.AssemblyEntryChecksNativeBlockMaps
import Translation.CellReductionPivotArithmetic
import Translation.TreeGaugeStack

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyCellBlocks
open CellReductionCredit (constant scalarAt scalarAt_eval constant_eval)
open TreeCandidate.Packed (realMatrix realVector)
open private cellTables fields from Translation.AssemblyCellBlockPack
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (L : Axes D R) (block : Values P (CVec (AssemblyCellBlocks.Packed.width L)))

def vectorEntry (i : Fin n) : Values (Vec n) R0 := tensorMap [a] =>
  letTensor result : R0 := ∑ᵀ over [a[j] as z] => δ[j, .integer i.val] * z;
  yieldTensors [result]

theorem vectorEntry_eval (a : Tensor (Vec n)) (i : Fin n) (o : Coord []) :
    read (vectorEntry i) a o = a (vecCoord i) := by
  change (∑ u : Coord [n], gate (u 0) i * a u) = _
  rw [sumVector]
  change (∑ j : Fin n, gate j i * a (vecCoord j)) = _
  simp [gate_eq, ite_mul]

def packedModeScalars (K : Fin D.mesh.count) : Values P (Mat (Fintype.card (L.cell K).modes) 13) :=
  block.pipeMaps (realMatrix (blockFieldOffset L K 13))

def modeCostView (K : Fin D.mesh.count) (label : Label) (j : Fin 13) : Values P R0 :=
  if h : label ∈ (L.cell K).modes then
    CellReductionPivot.entry (packedModeScalars L block K) ((L.cell K).modeIndex ⟨label,h⟩) j
  else constant 0

theorem modeCostView_eval (cs : ∀ K, AssemblyCellBlocks.Packed.Codes (L.cell K)) (w : Tensor P)
    (K : Fin D.mesh.count) (label : Label) (j : Fin 13) :
    scalarAt (modeCostView L block K label j) w =
      realColumn (L.cell K) (AssemblyCellBlocks.Packed.tables L cs block w K).modeScalars j label := by
  by_cases h : label ∈ (L.cell K).modes
  · rw [modeCostView, dite_eq_left h, CellReductionPivot.entry_eval, realColumn, CellAxes.lookup_of_mem _ _ _ h]
    rw [← show read (packedModeScalars L block K) w =
      ((packedModeScalars L block K).eval (.cons w .nil)).get .here from rfl, packedModeScalars, read_pipeMaps]
    rfl
  · rw [modeCostView, dite_eq_right h, constant_eval, realColumn, CellAxes.lookup_of_not_mem _ _ _ h]
    exact Int.cast_zero

def rowKappaView (K : Fin D.mesh.count) : Values P R0 :=
  (block.pipeMaps (realVector (blockFieldOffset L K 14) : Values _ (Vec 8))).pipeMaps (vectorEntry 1)

theorem rowKappaView_eval (cs : ∀ K, AssemblyCellBlocks.Packed.Codes (L.cell K))
    (w : Tensor P) (K : Fin D.mesh.count) :
    scalarAt (rowKappaView L block K) w =
      (AssemblyCellBlocks.Packed.tables L cs block w K).cellScalars (vecCoord 1) := by
  change read (rowKappaView L block K) w (fun j => j.elim0) = _
  rw [rowKappaView, read_pipeMaps, vectorEntry_eval, read_pipeMaps]
  rfl

def modeCostVector (K : Fin D.mesh.count) (labels : Fin n → Label) (j : Fin 13) :
    Values P (Vec n) :=
  TreeGaugePhysical.stackScalars (fun b => modeCostView L block K (labels b) j)

theorem modeCostVector_eval (cs : ∀ K, AssemblyCellBlocks.Packed.Codes (L.cell K)) (w : Tensor P)
    (K : Fin D.mesh.count) (labels : Fin n → Label) (j : Fin 13) :
    read (modeCostVector L block K labels j) w =
      fun o => realColumn (L.cell K) (AssemblyCellBlocks.Packed.tables L cs block w K).modeScalars j (labels (o 0)) := by
  funext o
  let i : Fin n := o 0
  have eta : vecCoord i = o := by
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    rfl
  rw [← eta, modeCostVector, TreeGaugePhysical.stackScalars_read]
  exact modeCostView_eval L block cs w K (labels i) j

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
