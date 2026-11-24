import Translation.AssemblyPotentialNativeMomentLayout
import Translation.AssemblyPotentialNativeMomentKernel
import Translation.AssemblyEntryChecksNativeStaticCells
import Translation.CellReductionCoverCertificate

namespace AlpogeBuckmaster.Translation.AssemblyPotential

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program CellCalculusRecord
open AssemblyCellBlocks.Packed AssemblyGamma
open TreeCandidate.Packed (complexMatrix realMatrix fieldOffset)
open TreeGaugePhysical (Queries)
open CellReduction (SharedRows)
open CellReductionCredit (ScalarMap constant)
open private combineMatrix sumMatrices scaleMatrix from Translation.AssemblyPotentialNativeMomentKernel
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 900000

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} {p : CellPlan n}
    {a : p.Inputs P l.rowCount k}

private def couplingOffset (K : Fin n) (i : ℕ) : ℕ :=
  fieldOffset 0 (AssemblyCouplingPacked.fields (l.rowCount K)
    (Fintype.card (p.modes K)) (a.couplingCodes K).groups k) i

def PotentialMomentLayout.portMatrix (_ : PotentialMomentLayout l a) (K : Fin n) :
    Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  (a.coupling K).pipeMaps (complexMatrix (couplingOffset (a := a) K 1))

def PotentialMomentLayout.keptMatrix (_ : PotentialMomentLayout l a) (K : Fin n) :
    Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  a.blocks.pipeMaps (complexMatrix (AssemblyEntryChecksNative.nativeBlockOffset l p K 0))

def PotentialMomentLayout.groupBalance (_ : PotentialMomentLayout l a) (K : Fin n)
    (g : Fin (a.couplingCodes K).groups) : ScalarMap P :=
  CellReductionPivot.entry ((a.coupling K).pipeMaps
    (realMatrix (couplingOffset (a := a) K 4) : Values _ (Mat (a.couplingCodes K).groups 6))) g 2

private def balance (K : Fin n) (ι : ℤ × ℤ) (j : Fin 2) : ScalarMap P :=
  let cell := p.cell l.rowCount K
  if h : ι ∈ cell.modes then
    CellReductionPivot.entry ((a.coupling K).pipeMaps
      (realMatrix (couplingOffset (a := a) K 3) : Values _ (Mat (Fintype.card cell.modes) 2)))
      (cell.modeIndex ⟨ι,h⟩) j
  else constant 0

def PotentialMomentLayout.invBalance (_ : PotentialMomentLayout l a) (K : Fin n)
    (ι : (shift.mesh.cells K).resolved) (j : Fin 12) : ScalarMap P :=
  CellReductionPivot.binary .div (constant 1) (balance (a := a) K ι.val (if j.val < 9 then 0 else 1))

def PotentialMomentLayout.keptResidual (m : PotentialMomentLayout l a) (K : Fin n) :
    Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  let J := fun term => keptMomentMap (m.kept K term) (l.toLayout.endpoints K)
  let amount := combineMatrix false (sumMatrices fun ι => sumMatrices fun j => J (.upper ι j))
    (scaleMatrix (constant 2) (sumMatrices fun ι => sumMatrices fun j => J (.mixed ι j)))
  let groups := sumMatrices fun g => scaleMatrix (m.groupBalance K g)
    (sumMatrices fun ι : (shift.mesh.cells K).resolved =>
      if ι.val ∈ AssemblyCouplingPacked.selected (p.cell l.rowCount K) ((a.couplingCodes K).groupModes g)
      then J (.group g ι) else NativeTensor.zero)
  [sumMatrices (fun ι => J (.localPart ι)), sumMatrices (fun ι => J (.absorb ι)),
    m.portMatrix K, groups, sumMatrices (fun ι => J (.error ι)),
    sumMatrices (fun ι => J (.long ι)), sumMatrices (fun ι => J (.high ι)), m.keptMatrix K].foldl
      (combineMatrix true) amount

def PotentialMomentLayout.portResidual (m : PotentialMomentLayout l a) (K : Fin n) :
    Values P (CMat (l.rowCount K) (l.rowCount K)) :=
  combineMatrix true (m.portMatrix K) (sumMatrices fun ι => sumMatrices fun j =>
    scaleMatrix (m.invBalance K ι j) (portGramMap (m.port K ι j) (m.projection K ι j)
      (l.toLayout.endpoints K) (shift.mesh.cells K).axis))

def PotentialMomentLayout.normalTest (m : PotentialMomentLayout l a) (K : Fin n)
    (ι : (shift.mesh.cells K).resolved) (j : Fin 12) (u : Fin (l.rowCount K))
    (i t : Fin (nativeTailDegree shift K ι.val j + 1)) : Certificate P [R0] where
  premise := ⟨[[]], .ret (.cons (.next .here) .nil)⟩
  conclusion := normalRegion (m.port K ι j) (m.projection K ι j)
    (l.toLayout.endpoints K) u i t (shift.mesh.cells K).axis

variable {t : TreeCandidate.Static.Plan l} (rows : TreeRowNative.Plan t)
    (tree : Values P t.Data) (q : Queries P l.embeddingCount terms t.keys)

def PotentialMomentLayout.gramTests (m : PotentialMomentLayout l a) (K : Fin n) : SharedRows P :=
  let range := nativeRangeOn rows tree q K
  [⟨_, restrictedGramCertificate _ _ range (m.keptResidual K)⟩,
   ⟨_, restrictedGramCertificate _ _ range (m.portResidual K)⟩]

private def PotentialMomentLayout.normalRegions (m : PotentialMomentLayout l a) (K : Fin n) :
    List (Region P [R0]) :=
  (Finset.univ : Finset ↥(shift.mesh.cells K).resolved).toList.flatMap fun ι =>
  (List.finRange 12).flatMap fun j =>
  (List.finRange (l.rowCount K)).flatMap fun u =>
  (List.finRange (nativeTailDegree shift K ι.val j + 1)).flatMap fun i =>
  (List.finRange (nativeTailDegree shift K ι.val j + 1)).map fun t =>
    (m.normalTest K ι j u i t).conclusion

def PotentialMomentLayout.normalTests (m : PotentialMomentLayout l a) (K : Fin n) : Certificate P [R0] where
  premise := ⟨[[]], .ret (.cons (.next .here) .nil)⟩
  conclusion := (m.normalRegions K).foldr Region.inter ⟨[], .ret .nil⟩

/-- These tests use the original row-range columns and the common polynomial tables. -/
def PotentialMomentLayout.momentRows (m : PotentialMomentLayout l a) : SharedRows P :=
  (List.finRange n).flatMap fun K =>
    ⟨_, m.normalTests K⟩ :: m.gramTests rows tree q K

end
end AlpogeBuckmaster.Translation.AssemblyPotential
