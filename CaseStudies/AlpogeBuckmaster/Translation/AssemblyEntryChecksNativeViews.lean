import Translation.AssemblyEntryChecksNativeReplay
import Translation.AssemblyEntryChecksNativeCosts
import Translation.AssemblyEntryChecksNativeOwnership
import Translation.AssemblyEntryChecksNativePressureMatrix
import Translation.AssemblyEntryChecksNativePressureSlices

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyRows AssemblyBlindness
open CellCalculusRecord (FiniteLayout)
open AssemblyCellBlocks AssemblyCellBlocks.Packed
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 950000

/-- The computed Gram, tail and direction views that complete the raw
assembly-block projections. All read the same parent tensor. -/
structure Calculated (P : TensorTy) (rows vars resolved gauges : ℕ) where
  remainder : Values P (CMat rows rows)
  tail : Fin resolved → Values P (Vec 5)
  gauge : Values P (CMat vars gauges)
  head : Values P (CMat vars resolved)

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k (Fin c) e m) (same : l.toLayout.mesh w = D.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)
local notation "L" => p.axes l w D same
local notation "W" => v.blockTables l w D same
local notation "R₀" => l.decodeWithPins w D same
local notation "Q" => l.withCharges w D same
local notation "block" => packedBlockView l w D same v

variable {T : TreeEntry Q R₀} (s : PackedSeeds P L T)
local notation "S" => s.decode w
local notation "A" => (CellLayerEntries.assembly (decodeEntries L W S))

abbrev NativeCalculated (plan : CellPlan n) (T : TreeEntry Q R₀) (K : Fin D.mesh.count) :=
  let a := (plan.axes l w D same).cell K
  Calculated P a.rows a.vars (Fintype.card (D.mesh.resolved K)) T.gauge.count

variable (rank : Fin D.mesh.count → ℕ) (factorInput : Values P (CVec (weightFactorWidth L rank)))

def cellViews (K : Fin D.mesh.count) (a : NativeCalculated l w D same p T K) :
    CellMaps P (cellShape (T := T) L rank K) := by
  let codes := fun (J : Fin D.mesh.count) => v.codes (J.cast (congrArg CellMesh.count same).symm)
  let tested (i : Fin (Fintype.card (D.mesh.tested K))) :=
    ((Fintype.equivFin (D.mesh.tested K)).symm i).val
  let resolved (i : Fin (Fintype.card (D.mesh.resolved K))) :=
    ((Fintype.equivFin (D.mesh.resolved K)).symm i).val
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ownerKeys L block codes K
  · exact expectedKeys L block K
  · exact modeCostVector L block K tested 9
  · exact modeCostVector L block K resolved 7
  · exact modeCostVector L block K resolved 8
  · exact kappaView l w D same v K
  · exact a.remainder
  · exact weightFactorView L rank factorInput K
  · exact a.tail
  · exact rowMapView L block K
  · exact a.gauge
  · exact a.head
  · exact pressureMatrixView L block s.coupling K
  · exact pressureSourceView L block K

structure CalculatedMatches (K : Fin D.mesh.count) (a : NativeCalculated l w D same p T K) : Prop where
  remainder : read a.remainder w = weightRemainder A (tailPolys L W (S).actuatorModel) K
  tail : ∀ i, read (a.tail i) w = AssemblyElimination.tailTable (D := Q) (R := R₀) K ((A).blocks K)
    ((Fintype.equivFin (D.mesh.resolved K)).symm i)
  gauge : read a.gauge w = gaugeTable T K ((L).var K)
  head : read a.head w = headTable Q R₀ K ((L).var K) (Fintype.equivFin (D.mesh.resolved K))

theorem cellViews_matches (K : Fin D.mesh.count) (a : NativeCalculated l w D same p T K)
    (h : CalculatedMatches l w D same v s K a) :
    CellMatches L W S (weightFactors L rank factorInput w S W) K
      (cellViews l w D same v s rank factorInput K a) w := by
  let codes := fun (J : Fin D.mesh.count) => v.codes (J.cast (congrArg CellMesh.count same).symm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.remainder, ?_, h.tail, ?_, h.gauge, h.head, ?_, ?_⟩
  · exact ownerKeys_eval L block codes S w K
  · exact expectedKeys_eval L block K w
  · exact modeCostVector_eval L block codes w K _ 9
  · exact modeCostVector_eval L block codes w K _ 7
  · exact modeCostVector_eval L block codes w K _ 8
  · exact kappaView_eval l w D same v S K
  · exact weightFactorView_eval L rank factorInput w S W K
  · exact packedRowMapView_eval l w D same v S K
  · exact packedPressureMatrixView_eval l w D same v s K
  · exact packedPressureSourceView_eval l w D same v K

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
