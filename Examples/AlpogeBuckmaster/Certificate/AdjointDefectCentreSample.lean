import Certificate.AdjointDefectCentre
import Certificate.AdjointDefectCentrePotentials
import Certificate.AdjointDefectCentreSecants
import Certificate.AdjointDefectDualLimit
import Certificate.AdjointDefectMatrixSecants
import Certificate.PotentialFlux

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode DefectFields
noncomputable section

abbrev CentreQuery (P : TensorTy) (k : ℕ) := [P,Vec k,R0,Vec 3]

private def baseQuery (P : TensorTy) (k : ℕ) :
    TensorMap (ParameterSecantQuery P k) (CentreQuery P k) :=
  tensorMap [w,q,σ,y,_h] => yieldTensors [w,q,σ,y]

private def potentialQuery (P : TensorTy) (k : ℕ) :
    TensorMap (ParameterSecantQuery P k) (SecantQuery P) :=
  tensorMap [w,_q,σ,y,h] => yieldTensors [w,σ,y,h]

/-- Join the checked adjoint and generator Hessian contractions to the
finite differences of the pressure, theta, phi, and flux in the same row. -/
def centreRemainderSecant (s : PotentialEntry.Layout P n k) (j : Fin k)
    (weight : TensorMap (CentreQuery P k) [R0])
    (transport lapZ generators : TensorMap (CentreQuery P k) [V3]) :
    TensorMap (ParameterSecantQuery P k) [V3] :=
  let cut := baseQuery P k
  let q := potentialQuery P k
  let series := s.series j
  let chart := s.seriesChart j
  let θ := PotentialEvaluation.vectorPotential chart series PotentialSeries.KeyLayout.theta
  let φ := PotentialEvaluation.vectorPotential chart series PotentialSeries.KeyLayout.phi
  let flux := PotentialEvaluation.fluxField chart series
  centreVector (cut.pipeMaps weight) (cut.pipeMaps transport) (cut.pipeMaps lapZ) (cut.pipeMaps generators)
    (q.pipeMaps (pressureGradientSecant (pressureField s j))) (q.pipeMaps (laplacianSecant θ))
    (q.pipeMaps (laplacianSecant φ)) (q.pipeMaps (matrixDivergenceSecant flux))

/-- The transport consumes both moved-centre samples and the fixed adjoint
samples without reading any independent derivative tables. -/
def centreTransportSample (freq : TensorMap (CentreQuery P k) [R0])
    (adjoint adjointTime : TensorMap (CentreQuery P k) [V3]) (adjointJac : TensorMap (CentreQuery P k) [J3])
    (centre : TensorMap (CentreQuery P k) [V3]) (centreJac : TensorMap (CentreQuery P k) [J3]) :
    TensorMap (CentreQuery P k) [V3] :=
  let y : TensorMap (CentreQuery P k) [V3] := tensorMap [_w,_q,_σ,y] => yieldTensors [y]
  (((freq.pairMaps y).pairMaps (adjoint.pairMaps adjointTime)).pairMaps
    (adjointJac.pairMaps (centre.pairMaps centreJac))).pipeMaps centreTransport

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
