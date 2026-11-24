import Translation.InstanceDataReductionNativeInputs
import Certificate.ModeCoverNativeChecks

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates
noncomputable section

/-- The coefficient and assembly certificates use the very cover tables,
cell shifts and exterior charges read by the seven-record decoder. -/
def InputLayout.coverChecks (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a) :
    ModeCoverNative.ChecksLayout s a v.cover.labels v.cover.width where
  tableData := v.cover.data
  table := v.cover.tables
  cellShift := v.cover.cellShift
  exterior := v.cover.charges

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
