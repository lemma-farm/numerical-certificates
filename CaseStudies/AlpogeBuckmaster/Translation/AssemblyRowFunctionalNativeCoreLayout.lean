import Translation.InstanceDataReductionNativeCompanionsPotential
import Translation.InstanceDataReductionNativeRows
import Translation.AssemblyCellLayer
import Translation.CellLeafBasisCandidate

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown.CertCell Assembly CellCalculus
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyRows AssemblyElimination
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 1500000

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P)
  (v : InputLayout s a) (w : Tensor P)
local notation "I" => InputLayout.inputs s a v w
local notation "b" => entries s a v.shells v.offset w
local notation "D₀" => replayData s a w v.reps b
local notation "same" => cellMesh s a w v.reps b
local notation "l" => CellCalculusRecord.FiniteLayout.forReduction s a.reduction a.cells

abbrev InputLayout.rowAxes := v.potentialAxes s a w

def InputLayout.rowBlockTables :=
  v.assembly.blockTables l w D₀ same

def InputLayout.rowPackedSeeds
    (closed : ∀ i, ((D₀).actuatorValues i).IsConjugateClosed (D₀).mesh.box) :
    PackedSeeds P (v.cellPlan.axes l w D₀ same)
      (TreeCandidate.decode (v.treeLayout s a w) (v.treeTables s a w)) :=
  v.cover.seeds l w D₀ same v.assembly s.weights.weights
    (WeightEnclosure.decodeWeights s.weights.weights (Reduction.weightData s (a.data w))).chart
    a.exterior a.exteriorData
    (TreeRowConditions.decodeRows (v.treeLayout s a w) (v.treeTables s a w) (v.rowsLayout s a w))
    closed

/-- Equip the installed entries with the model's checked actuator closure. -/
def InputLayout.rowSeeds
    (closed : ∀ i, ((I).D.actuatorValues i).IsConjugateClosed (I).D.mesh.box) :
    Seeds (I).D (I).R (I).T := by
  dsimp only [InputLayout.inputs]
  exact (v.rowPackedSeeds s a w closed).decode w

variable (radial height : (K : Fin n) → TensorMap [P]
  [EnergyLeaf.BasisCoefficients (CellCalculusRecord.FiniteLayout.basisDegree (rowLayout s).rowShift K)])

/-- These are the basis coefficients and local matrices already used by the cell energy replay. -/
def InputLayout.rowEnergy (K : Fin (D₀).mesh.count) :=
  CellCalculusRecord.FiniteLayout.energyTables l radial height w D₀ same K


end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
