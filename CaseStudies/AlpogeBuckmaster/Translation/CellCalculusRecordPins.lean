import Translation.CellCalculusRecordPinsCore
import Translation.PinFourier

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates Breakdown.CertCell CellCalculus
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

/-- The pin branch uses the exact Fourier coefficient of the decoded pin
field throughout the closed cell. -/
def FiniteLayout.decodeWithPins (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) :
    CellCalculusEntry (l.withCharges w D same) :=
  let Q := l.withCharges w D same
  withPinProfiles Q (l.decode w D same) (fun _ i ι p a b =>
    PinFourier.cellCoefficient (Q.pinValues i) Q.mesh.box Q.azimuthOrder ι p a b)

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
