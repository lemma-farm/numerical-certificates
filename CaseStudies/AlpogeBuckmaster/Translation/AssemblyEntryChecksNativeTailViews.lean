import Translation.AssemblyEntryChecksNativeTail
import Translation.AssemblyEntryChecksNativeTailInputs

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly TailBand
open Breakdown.CellCert.CellAnalysis (CellBox)
open CellCalculusRecord (FiniteLayout)
open AssemblyCellBlocks AssemblyCellBlocks.Packed

noncomputable section

private theorem tailTable_eq {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (K : Fin D.mesh.count) (B : CellBlocks (CellVars D R K)) (ι : D.mesh.resolved K)
    (degree : ℕ) (hd : ((R.layouts K).layout ι.val).degCoef = degree) :
    AssemblyElimination.tailTable K B ι =
      let b := B.budget ι.val
      let box := D.mesh.box K
      let az : ℤ := |labelAzimuth D.azimuthOrder ι.val|
      fun o =>
        ![b.hessFloor * hessTailGain box degree az -
            (b.gradCharge box degree az + b.gradPotential + b.gradLeak + b.globalLeak +
              b.velCharge / velTailGain box degree),
          b.gradAbsorb + b.gradPotential + b.gradLeak + b.globalLeak -
            (B.potentialStrainCost ι.val + B.pairingStrainCost ι.val + B.rowStrainCost ι.val),
          B.potentialCurlCost ι.val, b.curlAbsorb - B.potentialCurlCost ι.val,
          b.velAbsorb + b.velPotential + b.velLeak -
            (B.potentialVelCost ι.val + B.rowVelCost ι.val)] (o 0) := by
  unfold AssemblyElimination.tailTable AssemblyElimination.tailMargins totalStrainCost totalVelCost
  simp only [hd, Int.cast_abs]

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)
local notation "Q" => l.withCharges w D same
local notation "CellEntry" => l.decodeWithPins w D same
local notation "L" => p.axes l w D same
local notation "W" => v.blockTables l w D same
local notation "block" => packedBlockView l w D same v

variable (K : Fin D.mesh.count)
local notation "J" => Fin.cast (Eq.symm (congrArg CellMesh.count same)) K

/-- Replay the tail margins from the cell's packed budget, costs, endpoints and leaf floors. -/
def packedTailView (ι : D.mesh.resolved K) : Values P (Vec 5) :=
  let metadata := shift.mesh.cells J
  tailMarginsView metadata.axis (metadata.degree ι.val).2 |labelAzimuth D.azimuthOrder ι.val|
    (l.toLayout.endpoints J) (tailFloorView l J ι.val)
    (tailBudgetView L block K ι.val) (tailCostsView L block K ι.val)

set_option maxHeartbeats 650000 in
theorem packedTailView_eval {T : TreeEntry Q CellEntry} (s : Seeds Q CellEntry T)
    (u : (RowShift.certificate shift).witness) (hs : u.val = l.toLayout.rowData w)
    (ι : D.mesh.resolved K) :
    TreeCandidate.Program.read (packedTailView l w D same v K ι) w =
      AssemblyElimination.tailTable (D := Q) (R := CellEntry) K ((decodeEntries L W s).assembly.blocks K) ι := by
  let B := (decodeEntries L W s).assembly.blocks K
  have axis := tailAxisView_eq l w D same K u hs
  have degree : (((CellEntry).layouts K).layout ι.val).degCoef = ((shift.mesh.cells J).degree ι.val).2 :=
    tailDegree_eq l w D same K ι.val
  let cs := fun (I : Fin D.mesh.count) => v.codes (I.cast (congrArg CellMesh.count same).symm)
  have hb := tailBudgetView_eval L block cs w K ι.val
  have hc := tailCostsView_eval L block cs w s.actuatorModel K ι.val
  have hf := tailFloorView_eval l w D same K ι.val
  have hw := tailWallView_eval l w D same K
  have h := tailMarginsView_eval (shift.mesh.cells J).axis ((shift.mesh.cells J).degree ι.val).2
    |labelAzimuth D.azimuthOrder ι.val| (l.toLayout.endpoints J) (tailFloorView l J ι.val)
    (tailBudgetView L block K ι.val) (tailCostsView L block K ι.val) w
    (D.mesh.box K) (B.budget ι.val) (B.potentialStrainCost ι.val) (B.pairingStrainCost ι.val)
    (B.rowStrainCost ι.val) (B.potentialVelCost ι.val) (B.rowVelCost ι.val)
    (B.potentialCurlCost ι.val) axis hw hf hb hc
  exact h.trans (tailTable_eq (D := Q) K B ι _ degree).symm

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
