import Translation.AssemblyCellCouplingStatic
import Translation.AssemblyCellLayerResiduals
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open TreeCandidate.Packed (fieldOffset complexMatrix)
open TreeGauge (EntriesVanish productValue adjointValue)
open private fields cellTables from Translation.AssemblyCellBlockPack
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

private def subtractIdentity (n : ℕ) : Values (CMat n n) (CMat n n) :=
  tensorMap [a] =>
    letTensor out : CMat n n := ∑ᵀ (i,j) over [a[i,j] as z] => z - δ[i,j];
    yieldTensors [out]

private theorem subtractIdentity_read (a : Tensor (CMat n n)) (i j : Fin n) :
    TreeCandidate.Program.read (subtractIdentity n) a (pairCoord i j) =
      a (pairCoord i j) - if i.val = j.val then 1 else 0 := by
  change (∑ u : Coord [n,n], (a u - gateC i j) * gateC i (u 0) * gateC j (u 1)) = _
  rw [sumMatrix]
  change (∑ x : Fin n, ∑ y : Fin n, (a (pairCoord x y) - gateC i j) * gateC i x * gateC j y) = _
  simp only [Fin.val_inj]
  simp [gateC_eq, mul_ite]

def matrixDifference (n : ℕ) : TensorMap [CMat n n, CMat n n] [CMat n n] :=
  tensorMap [a,b] =>
    letTensor out : CMat n n := ∑ᵀ (i,j) over [a[i,j] as x,b[i,j] as y] => x-y;
    yieldTensors [out]

theorem matrixDifference_eval (a b : Tensor (CMat n n)) (i j : Fin n) :
    ((matrixDifference n).eval (.cons a (.cons b .nil))).get .here (pairCoord i j) =
      a (pairCoord i j) - b (pairCoord i j) := by
  change (∑ u : Coord [n,n], ∑ v : Coord [n,n],
    (a u - b v) * gateC i (u 0) * gateC j (u 1) * gateC i (v 0) * gateC j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin n, ∑ y : Fin n, ∑ s : Fin n, ∑ t : Fin n,
    (a (pairCoord x y) - b (pairCoord s t)) * gateC i x * gateC j y * gateC i s * gateC j t) = _
  simp [gateC_eq, mul_ite]

private theorem pairCoord_eta (o : Coord [i,j]) : pairCoord (o 0) (o 1) = o := by
  funext a
  fin_cases a <;> rfl

def inverseTable (a b : Values P (CMat n n)) : Values P (CMat n n) :=
  ((a.pairMaps b).pipeMaps (TreeGauge.complexProduct n n n)).pipeMaps (subtractIdentity n)

theorem inverseTable_read (a b : Values P (CMat n n)) (w : Tensor P) :
    TreeCandidate.Program.read (inverseTable a b) w =
      fun o => productValue (TreeCandidate.Program.read a w) (TreeCandidate.Program.read b w) o -
        if (o 0).val = (o 1).val then 1 else 0 := by
  funext o
  change Coord [n,n] at o
  rw [← pairCoord_eta o]
  rw [inverseTable, read_pipeMaps, read_pairKernel]
  exact subtractIdentity_read (productValue (TreeCandidate.Program.read a w) (TreeCandidate.Program.read b w))
    (o 0) (o 1)

def hermitianTable (a : Values P (CMat n n)) : Values P (CMat n n) :=
  (a.pairMaps (a.pipeMaps (TreeGauge.adjoint n))).pipeMaps (matrixDifference n)

theorem hermitianTable_read (a : Values P (CMat n n)) (w : Tensor P) :
    TreeCandidate.Program.read (hermitianTable a) w =
      fun o => TreeCandidate.Program.read a w o - adjointValue (TreeCandidate.Program.read a w) o := by
  funext o
  change Coord [n,n] at o
  rw [← pairCoord_eta o]
  rw [hermitianTable, read_pairKernel, read_pipeMaps]
  exact matrixDifference_eval (TreeCandidate.Program.read a w) (adjointValue (TreeCandidate.Program.read a w))
    (o 0) (o 1)

def matrixZeroRegion (m : Values P (CMat n n)) : Region P (Tests testWidth) :=
  fromKernel (ss := [[n,n]]) ((static m).pairMaps slack) (TreeGauge.zeroEntries n n)

theorem vanishes_of_mem (rs : List (Region P (Tests testWidth))) (w : (certificate rs).witness)
    (m : Values P (CMat n n)) (h : matrixZeroRegion m ∈ rs) :
    EntriesVanish (TreeCandidate.Program.read m w.val) := by
  intro ε he o
  have passed := witness_mem rs w _ h (fun _ => 0) ε he
  unfold matrixZeroRegion at passed
  rw [kernel_mem, TensorMap.pairMaps_eval, static_eval, readTuple, slack_eval] at passed
  exact passed.1 o

/-- Read a square matrix from the original assembly block. -/
def CellPlan.squareView (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n)
    (field : ℕ) : Values P (CMat (p.rows K) (p.rows K)) :=
  let start := (((List.finRange n).take K.val).map fun i => (fields (p.cell vars i)).sum).sum
  v.blocks.pipeMaps (complexMatrix (fieldOffset start (fields (p.cell vars K)) field))

def CellPlan.inverseChecks (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n) :
    List (Region P (Tests testWidth)) :=
  [matrixZeroRegion (inverseTable (p.squareView v K 4) (p.squareView v K 5)),
   matrixZeroRegion (hermitianTable (p.squareView v K 3))]

def CellPlan.inverseCertificate (p : CellPlan n) (v : p.Inputs P vars k) : Certificate P (Tests 0) :=
  certificate ((List.finRange n).flatMap (p.inverseChecks v))

private theorem start_cast {n m : ℕ} (e : n = m) (K : Fin m) (size : Fin n → ℕ) :
    (((List.finRange m).take K.val).map fun i => size (i.cast e.symm)).sum =
      (((List.finRange n).take (K.cast e.symm).val).map size).sum := by
  subst m
  rfl

private theorem matrix_cast (e : a = b) (f : Values P (CVec a)) (w : Tensor P) (off : ℕ) :
    TreeCandidate.Program.read ((e ▸ f : Values P (CVec b)).pipeMaps
      (complexMatrix (rows := r) (cols := c) off)) w =
      TreeCandidate.Program.read (f.pipeMaps (complexMatrix off)) w := by
  subst b
  rfl

theorem CellPlan.inverse_of_witness {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (D : CellLayerData k C e m) (p : CellPlan n) (v : p.Inputs P l.rowCount k)
    (w : (p.inverseCertificate v).witness) (same : l.toLayout.mesh w.val = D.mesh)
    (K : Fin D.mesh.count) :
    let L := p.axes l w.val D same
    let W := v.blockTables l w.val D same
    EntriesVanish (rowInverseResidual L W K) ∧
      EntriesVanish (fun o => (W K).rowWeight o - adjointValue (W K).rowWeight o) := by
  intro L W
  let atCell : Fin n := K.cast (congrArg CellMesh.count same).symm
  let start := (((List.finRange n).take atCell.val).map fun i => (fields (p.cell l.rowCount i)).sum).sum
  have offset_eq : (((List.finRange D.mesh.count).take K.val).map fun i => (fields (L.cell i)).sum).sum = start :=
    start_cast (congrArg CellMesh.count same) K (fun i => (fields (p.cell l.rowCount i)).sum)
  let view := ((p.width_axes l w.val D same).symm ▸ v.blocks :
    Values P (CVec (AssemblyCellBlocks.Packed.width L)))
  have table : W K = cellTables (p.cell l.rowCount atCell) (v.codes atCell) start (TreeCandidate.Program.read view w.val) := by
    exact congrArg (fun off => cellTables (p.cell l.rowCount atCell) (v.codes atCell) off
      (TreeCandidate.Program.read view w.val)) offset_eq
  have slot (f : ℕ) :
      TreeCandidate.Program.read (p.squareView v atCell f) w.val =
      TreeCandidate.Program.read (complexMatrix (fieldOffset start (fields (p.cell l.rowCount atCell)) f))
        (TreeCandidate.Program.read view w.val) := by
    have eq := matrix_cast (r := p.rows atCell) (c := p.rows atCell)
      (p.width_axes l w.val D same).symm v.blocks w.val (fieldOffset start (fields (p.cell l.rowCount atCell)) f)
    rw [read_pipeMaps] at eq
    exact eq.symm
  have full : TreeCandidate.Program.read (p.squareView v atCell 4) w.val = (W K).rowFull := by
    rw [table]
    exact slot 4
  have inv : TreeCandidate.Program.read (p.squareView v atCell 5) w.val = (W K).rowInverse := by
    rw [table]
    exact slot 5
  have weight : TreeCandidate.Program.read (p.squareView v atCell 3) w.val = (W K).rowWeight := by
    rw [table]
    exact slot 3
  let regions : List (Region P (Tests 0)) := (List.finRange n).flatMap (p.inverseChecks v)
  let witness : (certificate regions).witness := w
  have member : atCell ∈ List.finRange n := List.mem_finRange atCell
  have checkedInverse := vanishes_of_mem regions witness (inverseTable (p.squareView v atCell 4) (p.squareView v atCell 5))
    (List.mem_flatMap.mpr ⟨atCell, member, by simp [CellPlan.inverseChecks]⟩)
  have checkedWeight := vanishes_of_mem regions witness (hermitianTable (p.squareView v atCell 3))
    (List.mem_flatMap.mpr ⟨atCell, member, by simp [CellPlan.inverseChecks]⟩)
  rw [inverseTable_read, full, inv] at checkedInverse
  rw [hermitianTable_read, weight] at checkedWeight
  exact ⟨checkedInverse, checkedWeight⟩

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
