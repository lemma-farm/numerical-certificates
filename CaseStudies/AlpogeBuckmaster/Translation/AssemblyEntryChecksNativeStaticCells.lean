import Translation.AssemblyEntryChecksNativeShape
import Translation.AssemblyEntryChecksNativeTailGram
import Translation.AssemblyEntryChecksNativeGramStack
import Translation.AssemblyEntryChecksNativeTailViews
import Translation.AssemblyEntryChecksNativePolynomialSelect
import Translation.AssemblyGammaNativeRangeInputs

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open CellCalculusRecord (FiniteLayout)
open TreeCandidate.Packed (complexMatrix realMatrix realVector intVector fieldOffset)
open AssemblyGamma (nativeGaugeTable nativeHeadTable)
open TreeGaugePhysical
open CellReductionCredit (constant)
open private fields from Translation.AssemblyCellBlockPack
open private transpose from Translation.AssemblyEntryChecksNativeBlockMaps
open private gatherOn from Translation.TreeGaugeDirectionMaps
open private zeroTailGram from Translation.AssemblyEntryChecksNativeTailGram
noncomputable section

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (p : CellPlan n) (v : p.Inputs P l.rowCount k)

def nativeBlockOffset (K : Fin n) (i : ℕ) : ℕ :=
  fieldOffset (((List.finRange n).take K.val).map (fun j => (fields (p.cell l.rowCount j)).sum)).sum
    (fields (p.cell l.rowCount K)) i

private theorem prefix_cast {m n : ℕ} (h : n = m) (K : Fin m) (f : Fin n → ℕ) :
    (((List.finRange m).take K.val).map (fun j => f (j.cast h.symm))).sum =
      (((List.finRange n).take (K.cast h.symm).val).map f).sum := by
  subst m
  rfl

theorem nativeBlockOffset_eq (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (i : ℕ) :
    blockFieldOffset (p.axes l w D same) K i =
      nativeBlockOffset l p (K.cast (congrArg CellMesh.count same).symm) i := by
  exact congrArg
    (fun off => fieldOffset off (fields (p.cell l.rowCount (K.cast (congrArg CellMesh.count same).symm))) i)
    (prefix_cast (congrArg CellMesh.count same) K (fun j => (fields (p.cell l.rowCount j)).sum))

private def staticColumn {cols : ℕ} (s : CellAxes) (a : Values P (Mat (Fintype.card s.modes) cols))
    (ι : Label) (j : Fin cols) : Values P R0 :=
  if h : ι ∈ s.modes then CellReductionPivot.entry a (s.modeIndex ⟨ι,h⟩) j else constant 0

private def nativeTestAddress (s : RowShift.Layout n) (K : Fin n)
    (i : Fin (Fintype.card (NativeTested s K))) : Label × ℕ :=
  let test := (Fintype.equivFin (NativeTested s K)).symm i
  (test.1.val, test.2.val)

private def staticOwner (K : Fin n) (i : Fin (p.rows K)) : Label × ℕ :=
  let c := v.codes K
  ((c.rowLabels i 0, c.rowLabels i 1), c.rowTests i)

private def modeCost (K : Fin n) (ι : Label) (j : Fin 13) : Values P R0 :=
  staticColumn (p.cell l.rowCount K) ((v.blocks).pipeMaps (realMatrix (nativeBlockOffset l p K 13))) ι j

private def tailBudgetMap (K : Fin n) (ι : Label) : TensorMap [P] R8 :=
  let f := staticColumn (p.cell l.rowCount K)
    ((v.blocks).pipeMaps (realMatrix (cols := 8) (nativeBlockOffset l p K 12))) ι
  (f 0).pairMaps ((f 1).pairMaps ((f 2).pairMaps ((f 3).pairMaps
    ((f 4).pairMaps ((f 5).pairMaps ((f 6).pairMaps (f 7)))))))

private def tailCostMap (K : Fin n) (ι : Label) : TensorMap [P] TailCosts :=
  let f := modeCost l p v K ι
  (f 3).pairMaps ((f 6).pairMaps ((f 7).pairMaps ((f 4).pairMaps ((f 8).pairMaps (f 5)))))

private def resolved (K : Fin n) (i : Fin (Fintype.card ((shift.mesh.cells K).resolved : Type))) :
    Label :=
  ((Fintype.equivFin ((shift.mesh.cells K).resolved : Type)).symm i).val

private def tested (K : Fin n) (i : Fin (Fintype.card ((shift.mesh.cells K).tested : Type))) :
    Label :=
  ((Fintype.equivFin ((shift.mesh.cells K).tested : Type)).symm i).val

private def squarePressure (K : Fin n) (address : Fin pressure → Fin (l.rowCount K))
    (a : Values (CVec size) (CMat (l.rowCount K) (l.rowCount K)))
    (view : Values P (CVec size)) (right : Bool) : Values P (CMat pressure (l.rowCount K)) :=
  view.pipeMaps (TreeCandidate.Packed.gather
    (if right then a.pipeMaps (transpose (l.rowCount K)) else a) address id)

private def pressureMatrixMap (K : Fin n) (address : Fin pressure → Fin (l.rowCount K)) (f : Fin 6) :
    Values P (CMat pressure (l.rowCount K)) :=
  let slot := f.val / 2
  let right := f.val % 2 == 1
  if f.val < 4 then
    squarePressure l K address (complexMatrix (nativeBlockOffset l p K slot)) v.blocks right
  else
    let off := fieldOffset 0
      (AssemblyCouplingPacked.fields (l.rowCount K) (Fintype.card (p.modes K)) (v.couplingCodes K).groups k) 1
    squarePressure l K address (complexMatrix off) (v.coupling K) right

private def pressureSourceMap (K : Fin n) (address : Fin pressure → Fin (l.rowCount K)) (f : Fin 3)
    (i : Fin (Fintype.card (p.modes K))) (j : Fin 12) (u : Fin (p.degree K + 1)) :
    Values P (CMat pressure (p.degree K + 1)) :=
  v.blocks.pipeMaps (TreeCandidate.Packed.gather
    ((polynomialBlock (nativeBlockOffset l p K (f.val + 7))).pipeMaps (polynomialSlice i j u))
    address id)

private def gramModes (K : Fin n) (ι : Label) (strain : Bool) :
    Values P (CMat (p.rows K) (p.rows K)) :=
  let c := p.cell l.rowCount K
  if h : ι ∈ c.modes then
    let coeff := v.blocks.pipeMaps (polynomialBlock (d := c.tailDegree) (nativeBlockOffset l p K 11))
    tailGramViewAt coeff (c.modeIndex ⟨ι,h⟩) (l.toLayout.endpoints K) (shift.mesh.cells K).axis strain
  else zeroTailGram (p.rows K)

variable (t : TreeCandidate.Static.Plan l) (tree : Values P t.Data)
    (q : TreeGaugePhysical.Queries P l.embeddingCount terms t.keys) (row : Values P (RowFamily.Data shift.rows))
    (rank : Fin n → ℕ) (factorInput : Values P (CVec (∑ K, rank K * p.rows K)))

/-- Compile the assembly entry tests using only the fixed mesh, tree and
assembly layouts. The decoded paper records enter the soundness proof. -/
def staticCells (K : Fin n) : CellMaps P (nativeShape l p t.gaugeClasses rank K) :=
  let code := staticOwner l p v K
  let costs := modeCost l p v K
  let vec (a : ℕ) (ι : Fin a → Label) (j : Fin 13) := TreeGaugePhysical.stackScalars fun b => costs (ι b) j
  let rowKappa := (v.blocks.pipeMaps (realVector (n := 8) (nativeBlockOffset l p K 14))).pipeMaps (vectorEntry 1)
  let kappa := l.kappa.pipeMaps (vectorEntry K)
  let g := complexGrid fun i j => row.pipeMaps (signedGramEntry shift.rows K (code i) (code j))
  let test := TreeGaugePhysical.stackScalars fun i => row.pipeMaps (testWeight shift.rows K (code i).1)
  let weighted := weightRemainderView (v.blocks.pipeMaps (complexMatrix (nativeBlockOffset l p K 3)))
    g test (vec _ (fun i => (code i).1) 9)
    (stackGrams fun i => gramModes l p v K (resolved (shift := shift) K i) true)
    (stackGrams fun i => gramModes l p v K (resolved (shift := shift) K i) false)
    (vec _ (resolved (shift := shift) K) 7) (vec _ (resolved (shift := shift) K) 8)
  { owners := v.blocks.pipeMaps (intVector fun i => (Encodable.encode (code i) : ℤ))
    expected := v.blocks.pipeMaps (intVector fun i => (Encodable.encode (nativeTestAddress shift K i) : ℤ))
    leak := vec _ (tested (shift := shift) K) 9
    strain := vec _ (resolved (shift := shift) K) 7
    velocity := vec _ (resolved (shift := shift) K) 8
    kappa := TreeGaugePhysical.stackScalars ![rowKappa, CellReductionPivot.binary .sub kappa rowKappa]
    remainder := weighted
    weights := factorInput.pipeMaps (complexMatrix (∑ i ∈ Finset.Iio K, rank i * p.rows i))
    tail i :=
      let ι := resolved (shift := shift) K i
      let c := shift.mesh.cells K
      tailMarginsView c.axis (c.degree ι).2 |labelAzimuth shift.rows.azimuthOrder ι|
        (l.toLayout.endpoints K) (tailFloorView l K ι) (tailBudgetMap l p v K ι) (tailCostMap l p v K ι)
    rowMap := v.blocks.pipeMaps (complexMatrix (nativeBlockOffset l p K 2))
    gauge := nativeGaugeTable t tree q K
    head := gatherOn tree (nativeHeadTable l q K) id id
    pressureMatrix := pressureMatrixMap l p v K (nativePressureAddress l K)
    pressureSource := pressureSourceMap l p v K (nativePressureAddress l K) }

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
