import Certificate.AssemblyPotentialNativeLocal
import Translation.AssemblyPotentialNativeStrict
import Translation.AssemblyRowFunctionalNativeBudgetStatic
import Translation.CellReductionRecord

namespace AlpogeBuckmaster.Translation.AssemblyPotential.Packed

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Breakdown.CertCell.CellCalculus CellCalculusRecord Assembly AssemblyCellBlocks
open AssemblyCellBlocks.Packed
open CellReductionCredit (ScalarMap constant)
open CellReductionPivot (binary entry)
open AssemblyEntryChecksNative (vectorEntry)
open TreeCandidate.Packed (fieldOffset realMatrix)
open private errorMargin from Translation.AssemblyRowFunctionalNativeBudgetPacked
open private wallEndpoint from Translation.CellCalculusRecord
noncomputable section

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)

private def offset (K : Fin n) (i : ℕ) : ℕ :=
  fieldOffset 0 (AssemblyCouplingPacked.fields (l.rowCount K)
    (Fintype.card (p.modes K)) (v.couplingCodes K).groups k) i

private def leafCost (K : Fin n) (ι : ℤ × ℤ) (j : Fin 6) : ScalarMap P :=
  if h : ι ∈ (l.leaf.mesh.cells K).resolved then
    if hj : j.val < 3 then
      let member := Finset.mem_image_of_mem WeightEnclosure.labelRepresentative h
      (l.leaf.floors K ⟨_, member⟩).pipeMaps (vectorEntry (![3,4,2] (⟨j.val,hj⟩ : Fin 3)))
    else
      (l.leaf.field K ⟨ι,h⟩).penalties.pipeMaps (vectorEntry j)
  else constant 0

private def balanceCost (K : Fin n) (ι : ℤ × ℤ) (j : Fin 2) : ScalarMap P :=
  if h : ι ∈ p.modes K then
    entry ((v.coupling K).pipeMaps (realMatrix (offset l v K 3)))
      (p.modeIndex K ⟨ι,h⟩) j
  else constant 0

private def groupCost (K : Fin n) (g : ℕ) (j : Fin 6) : ScalarMap P :=
  if hg : g < (v.couplingCodes K).groups then
    entry ((v.coupling K).pipeMaps (realMatrix (offset l v K 4))) ⟨g,hg⟩ j
  else constant 0

private def radiusCost (K : Fin n) : ScalarMap P :=
  let r₂ := l.toLayout.walls.pipeMaps (wallEndpoint K 1)
  if (shift.mesh.cells K).axis then binary .div r₂ r₂ else r₂

/-- All local scalar operands read their original coordinates in the shared
assembly header, reduction model, mesh and leaf tables. -/
def staticLocalOperands (model : InstanceModel.Layout n)
    (data : TensorMap [P] [InstanceModel.Data model]) : LocalOperands P n where
  header K j := (localStrictInputs (v.coupling K) (offset l v K 2)).pipeMaps (vectorEntry j)
  errors K j := errorMargin model data K (![6,7,2,3] j)
  mode := AssemblyRows.staticRowModeCost l v
  leaf := leafCost l
  balance := balanceCost l v
  group := groupCost l v
  radius := radiusCost l
  longCut := l.longCut
  potentialCut K := (v.couplingCodes K).longCut
  groups K := (v.couplingCodes K).groups
  resolved K := (shift.mesh.cells K).resolved
  band K := (shift.mesh.cells K).band


end
end AlpogeBuckmaster.Translation.AssemblyPotential.Packed
