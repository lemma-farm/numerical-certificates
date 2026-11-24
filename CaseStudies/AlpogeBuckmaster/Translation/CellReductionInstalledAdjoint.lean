import Translation.CellReductionInstalledScalars
import Translation.AdjointDefectNativeRowLayout

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout
open NumericalCertificates
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources AdjointDefectLayout nativeAdjointRows)
noncomputable section
set_option maxHeartbeats 1100000

variable {s : Layout n width c e m} {extra : ℕ} {l : Record s extra}
variable (blocks : ScalarTail.Blocks s (Data s extra) degree terms) (src : Sources s (Data s extra))
variable (z : CellLayout s extra l (scalarSources s extra blocks src))
variable (rows : AdjointDefectLayout s (Data s extra))

/-- Attach the entire active adjoint-row family to the cell and scalar
checks, sharing the installed reduction and its packed caps. -/
def withAdjoint :=
  join (identityView (Data s extra)) (identityView (Data s extra))
    (withScalars blocks src z) (nativeAdjointRows s z.source rows)

variable (w : (withAdjoint blocks src z rows).witness)

def scalarsFromAdjoint : (withScalars blocks src z).witness :=
  firstWitness (identityView _) (identityView _) (withScalars blocks src z) (nativeAdjointRows s z.source rows) w

def adjointRowsPass : (nativeAdjointRows s z.source rows).witness :=
  lastWitness (identityView _) (identityView _) (withScalars blocks src z) (nativeAdjointRows s z.source rows) w

theorem reductionPass :
    IncludedAt (z.source.data w.val) (InstanceData.Reduction.certificate s).premise
      (InstanceData.Reduction.certificate s).conclusion := by
  let cell := cellPass blocks src z (scalarsFromAdjoint blocks src z rows w)
  let u := z.cellProgramPass cell
  let r := reductionWitness (s := s) (extra := extra) (cells := z.programs) u
  have same : r.val = z.source.data w.val := reductionWitness_val (s := s) (extra := extra) (cells := z.programs) u
  exact same ▸ r.property

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
