import Translation.AssemblyRowFunctionalNativeActuatorProgram
import Translation.AssemblyCellCouplingStatic
import Translation.TreeGaugeEndpointCodes

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram

open NumericalCertificates RealNode ComplexNode TensorMap
open Breakdown Breakdown.CertCell Breakdown.CertCell.Assembly AssemblyCellBlocks.Packed
open TreeCandidate.Packed (fieldOffset realVector realMatrix)
open private fields from Translation.AssemblyCellBlockPack
open private cellTables from Translation.AssemblyCellBlockPack
open private read from Translation.AssemblyCellBlockPack
open private flagSet from Translation.AssemblyCellBlocks

/-- Both group caps are projected from the same amplitude columns used by
the decoded potential data. -/
def groupCapView (data : TensorMap [P] [AssemblyCouplingPacked.Data vars modes groups k])
    (g : Fin groups) (curl : Bool) : TensorMap [P] [R0] :=
  data.pipeMaps ((realMatrix (rows := groups) (cols := 6) (fieldOffset 0 (AssemblyCouplingPacked.fields vars modes groups k) 4)).pipeMaps
    (tensorMap [a] =>
      letTensor out : R0 := ∑ᵀ over [a[i,j]] =>
        δ[i,.integer g.val] * δ[j,.integer (if curl then 5 else 3)] * a;
      yieldTensors [out]))

private theorem matrixEntry_eval (a : Tensor (Mat groups 6)) (g : Fin groups) (j : Fin 6) :
    (∑ u : Coord [groups,6], ((if (u 0).val - (g.val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) *
      ((if (u 1).val - (j.val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) * a u) = a (pairCoord g j) := by
  rw [sumMatrix]
  change (∑ v : Fin groups, ∑ q : Fin 6, ((if (v.val : ℤ) - g.val = 0 then 1 else 0 : ℤ) : ℝ) *
    ((if (q.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ) * a (pairCoord v q)) = _
  simp [sub_eq_zero,Fin.val_inj,apply_ite,ite_mul]

theorem groupCapView_at {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}
    {L : AssemblyCellBlocks.Axes D R} (l : AssemblyCouplingPacked.Layout P L) (w : Tensor P)
    (K : Fin D.mesh.count) (g : Fin (l.codes K).groups) (curl : Bool) :
    scalar (groupCapView (l.data K) g curl) w =
      if curl then (AssemblyCouplingPacked.potential l w K).groupCurl g
      else (AssemblyCouplingPacked.potential l w K).groupVel g := by
  let a : Tensor (Mat (l.codes K).groups 6) :=
    NativeProgram.read (realMatrix (l.offset K 4)) (l.cell w K)
  have h := matrixEntry_eval a g (if curl then 5 else 3)
  unfold groupCapView scalar NativeProgram.read
  simp only [pipeMaps_eval]
  rw [NativeProgram.read_eval (l.data K)]
  change (((_ : TensorMap [Mat (l.codes K).groups 6] [R0]).eval
    ((realMatrix (l.offset K 4)).eval (.cons (l.cell w K) .nil))).get .here _) = _
  rw [NativeProgram.read_eval (realMatrix (rows := (l.codes K).groups) (cols := 6) (l.offset K 4))]
  cases curl
  · exact h
  · exact h

/-- The actuator error budget reads the fourth scalar in the original cell block. -/
def actuatorCapView (p : CellPlan n) (vars : Fin n → ℕ)
    (blocks : TensorMap [P] [CVec (p.width vars)]) (K : Fin n) : TensorMap [P] [R0] :=
  let start := (((List.finRange n).take K.val).map fun i => (fields (p.cell vars i)).sum).sum
  (blocks.pipeMaps (realVector (fieldOffset start (fields (p.cell vars K)) 14))).pipeMaps
    (PairSurrogate.Native.vectorEntry 8 3)

/-- The active actuator modes depend only on the code table. -/
def actuatorLabels (s : AssemblyCellBlocks.CellAxes) (c : Codes s) : Finset (ℤ × ℤ) :=
  s.modes.filter fun ι => s.lookup (fun a => c.labelFlags a 1) ι ≠ 0

def actuatorRowLabel {s : AssemblyCellBlocks.CellAxes} (c : Codes s) (j : Fin s.rows) : ℤ × ℤ :=
  (c.rowLabels j 0,c.rowLabels j 1)

theorem packed_actuatorLabels {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}
    (L : AssemblyCellBlocks.Axes D R) (c : ∀ K, Codes (L.cell K))
    (view : TensorMap [P] [CVec (AssemblyCellBlocks.Packed.width L)]) (w : Tensor P)
    (model : Fin D.mesh.count → ℕ → ℝ → Space → Space) (K : Fin D.mesh.count) :
    (AssemblyCellBlocks.decodeBlocks L (AssemblyCellBlocks.Packed.tables L c view w) model K).actuatorRows =
      actuatorLabels (L.cell K) (c K) := by
  change (L.cell K).modes.filter (fun ι => (L.cell K).lookup (fun j =>
      TreeCandidate.Program.read (TreeCandidate.Packed.intMatrix (c K).labelFlags) (NativeProgram.read view w)
        (pairCoord j 1)) ι ≠ 0) = _
  rw [TreeGaugePhysical.intMatrix_read]
  rfl

theorem packed_actuatorRowLabel {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}
    (L : AssemblyCellBlocks.Axes D R) (c : ∀ K, Codes (L.cell K))
    (view : TensorMap [P] [CVec (AssemblyCellBlocks.Packed.width L)]) (w : Tensor P)
    (model : Fin D.mesh.count → ℕ → ℝ → Space → Space) (K : Fin D.mesh.count) (j : Fin (L.cell K).rows) :
    (AssemblyCellBlocks.decodeBlocks L (AssemblyCellBlocks.Packed.tables L c view w) model K).rowLabel j =
      actuatorRowLabel (c K) j := by
  change (TreeCandidate.Program.read (TreeCandidate.Packed.intMatrix (c K).rowLabels) (NativeProgram.read view w)
    (pairCoord j 0), TreeCandidate.Program.read (TreeCandidate.Packed.intMatrix (c K).rowLabels)
      (NativeProgram.read view w) (pairCoord j 1)) = _
  rw [TreeGaugePhysical.intMatrix_read]
  rfl

end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
