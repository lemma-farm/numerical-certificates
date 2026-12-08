import Translation.AssemblyEliminationNativeViews
import Translation.AssemblyEliminationPositiveProgram
import Translation.AssemblyGammaNativeRangeInputs
import Translation.EnergyLeafNativeOperands

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates Breakdown.CertCell
open CellReduction (join identityView)
noncomputable section

/-- Native elimination checks reuse the original row-weight matrix directly. -/
def CellPlan.nativeEliminationCertificate (p : CellPlan n) (v : p.Inputs P vars k)
    (mesh : CellMesh.Layout n) (order : ℕ) (F : FormViews P vars p.rows cols p.degree) :=
  join (identityView P) (identityView P) (p.guards v mesh order).certificate (F.checks mesh).certificate

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates
open Breakdown.CertCell CellCalculus Assembly
open CellCalculusRecord (FiniteLayout)
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyElimination
open AssemblyGamma (nativeLabelCount nativeInputRange)
open TreeGaugePhysical (Queries)
noncomputable section

set_option maxRecDepth 2500
set_option quotPrecheck false
set_option hygiene false

variable {n width c e m : ℕ} {P : TensorTy}

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)

local notation "l" => a.cells.forReduction s a.reduction
local notation "shift" => (rowLayout s).rowShift

variable (q : Queries P (l).embeddingCount terms v.tree.keys)
variable (radial height : (I : Fin n) → TensorMap [P] [EnergyLeaf.BasisCoefficients (FiniteLayout.basisDegree shift I)])

abbrev InputLayout.eliminationCols (I : Fin n) :=
  AssemblyGamma.rangeWidth ((l).rowCount I) v.tree.slaved v.tree.gaugeClasses (nativeLabelCount shift I)

private def eliminationEnergy (I : Fin n) :=
  EnergyLeaf.nativeEnergyFormMap l I (radial I) (height I)

def InputLayout.eliminationProgram :=
  let cols := v.eliminationCols s a
  let energy := eliminationEnergy s a radial height
  let F := v.cellPlan.formViews l v.assembly (shift).rows.azimuthOrder cols (nativeInputRange s a v q) energy
  v.cellPlan.nativeEliminationCertificate v.assembly (shift).mesh (shift).rows.azimuthOrder F

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
