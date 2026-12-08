import Certificate.PotentialScalarEval

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode PotentialEvaluation
noncomputable section

private def pressureTerm (s : PotentialSeries.ScalarLayout P) (key : PotentialSeries.Key) :
    TensorMap (RadialPrepared P) [R0] :=
  (scalarPotential s (2*key.1.2-key.1.1) (key.1.1*ProfileKey.azimuthOrder) key.2 false).pipeMaps
    (tensorMap [z] =>
      letTensor out : R0 := ∑ᵀ over [z] => z.re;
      yieldTensors [out])

private def addPressure : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor out : R0 := ∑ᵀ over [a,b] => a+b;
    yieldTensors [out]

private def pressureSum (s : PotentialSeries.Layout P) :
    List PotentialSeries.Key → TensorMap (RadialPrepared P) [R0]
  | [] => .bind (t := R0) (∑ᵀ over [] => 0) (.ret (.cons .here .nil))
  | a::rest => ((pressureTerm (s.data a).pressure a).pairMaps (pressureSum s rest)).pipeMaps addPressure

/-- The adjoint pressure uses the potential series in its own packed row. -/
def pressureField (s : PotentialEntry.Layout P n k) (j : Fin k) : TensorMap [P,R0,Vec 3] [R0] :=
  (radialPrepared (s.seriesChart j)).pipeMaps
    (pressureSum (s.series j) (s.series j).keys.toFinset.toList)

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
