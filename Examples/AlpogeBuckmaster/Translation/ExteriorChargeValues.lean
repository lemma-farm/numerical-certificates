import Certificate.ExteriorCoverData
import Auxiliary.FarFieldValues

namespace AlpogeBuckmaster.Translation.ExteriorCoverData

open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Breakdown.CertCell.TailBand
noncomputable section

def realAt (w : Tensor (CVec width)) (slot : Fin width) : ℝ :=
  (w (vecCoord slot)).re

private def penaltiesAt (a : ChargeLayout width) (w : Tensor (CVec width)) (p : ℝ × ℝ) :=
  a.penalties.eval (FarField.planeInput w p)

def decodeCharges (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) : EntryCharges where
  strain := (FarField.exteriorCharges s w).curl (0,0)
  meanGrad := (FarField.exteriorCharges s w).product (0,0)
  waveGrad := (FarField.exteriorCharges s w).gradient (0,0)
  length := (FarField.exteriorCharges s w).length (0,0)
  curlCharge p := (penaltiesAt a w p).get .here FarField.scalarCoord
  gradCharge p := (penaltiesAt a w p).get (.next .here) FarField.scalarCoord
  velCharge p := (penaltiesAt a w p).get (.next (.next .here)) FarField.scalarCoord
  stretchConst := realAt w a.stretch

end
end AlpogeBuckmaster.Translation.ExteriorCoverData
