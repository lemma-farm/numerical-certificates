import Translation.AssemblyCellBlockStatic
import Translation.AssemblyCouplingPacked

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode Breakdown.CertCell CellCalculus CellCalculusRecord
noncomputable section

/-- The polynomial table, potential and gamma projections all use the same
fixed cell order, mode dictionary and native variable indices. -/
structure CellPlan.Inputs (p : CellPlan n) (P : TensorTy) (vars : Fin n → ℕ) (k : ℕ) where
  codes : ∀ K, Codes (p.cell vars K)
  blocks : TensorMap [P] [CVec (p.width vars)]
  couplingCodes : ∀ K, AssemblyCouplingPacked.Codes (Fintype.card (p.modes K))
  coupling : ∀ K, TensorMap [P] [AssemblyCouplingPacked.Data (vars K)
    (Fintype.card (p.modes K)) (couplingCodes K).groups k]

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)

def CellPlan.Inputs.couplingLayout : AssemblyCouplingPacked.Layout P (p.axes l w D same) where
  codes K := v.couplingCodes (K.cast (congrArg CellMesh.count same).symm)
  data K := v.coupling (K.cast (congrArg CellMesh.count same).symm)

/-- The assembled blocks and coupling entries both read the parent tensor.
The potential decoder yields its canonical projection and pairing matrices. -/
def CellPlan.Inputs.blockTables : Tables (p.axes l w D same) :=
  p.tables l w D same v.codes v.blocks

theorem CellPlan.Inputs.canonical :
    AssemblyPotential.Canonical (AssemblyCouplingPacked.decode (v.couplingLayout l w D same) w) :=
  AssemblyCouplingPacked.canonical _ w

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
