import Translation.AssemblyEliminationViews
import Translation.AssemblyEliminationBandOperands
import Translation.AssemblyEliminationBandGramProgram
import Translation.AssemblyEliminationTopViews
import Translation.AssemblyEliminationFormCertificate

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges CellPlan.axes CellPlan.cell

def CellPlan.formViews {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (p : CellPlan n)
    (v : p.Inputs P l.rowCount k) (order : ℕ) (cols : Fin n → ℕ)
    (range : ∀ K, Values P (CMat (l.rowCount K) (cols K)))
    (energy : ∀ K, Values P (CMat (l.rowCount K) (l.rowCount K))) :
    FormViews P l.rowCount p.rows cols p.degree where
  range := range
  remainder K :=
    let walls := l.toLayout.endpoints K
    let labels := (shift.mesh.cells K).band
    residualView (p.keptView v K false) (p.keptView v K true) (p.topView l v K)
      (p.bandEnergyView v walls labels order K)
      (schurView (p.rowMapView v K) (p.bandRowView v walls labels order K) (p.squareView v K 5))
      (l.cellForm K) (energy K)
  dominance K := p.dominanceView v K (p.bandGramView v (l.toLayout.endpoints K) shift.mesh order K)
  zeroError K ι j u := p.zeroErrorView v (l.toLayout.endpoints K) K (range K) order ι j u

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
