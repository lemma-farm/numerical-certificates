import Certificate.PressureTensor
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode

/-- Read the same centre block that supplies the affine profile's phase. -/
def shiftPressureInput (s : ShiftEnclosure.Layout) :
    TensorMap [ShiftEnclosure.Data s,Vec m,Vec s.chart.parameters,R0,Vec 3]
      (Input (s.centre.chart s.chart)
        (ProfileField.Data (s.centre.chart s.chart) s.centre.members).shape.head! m) :=
  tensorMap [w,p,q,σ,y] =>
    letTensor family : ProfileField.FamilyData s.chart s.centre s.tangents :=
      ShiftEnclosure.slice w scalarWidth;
    letTensor centre : ProfileField.Data (s.centre.chart s.chart) s.centre.members :=
      ProfileField.extract s.chart s.centre (ProfileField.header s.chart) family;
    yieldTensors [centre,p,q,σ,y]

/-- Pressure jet from the existing packed shift data and separate pressure table. -/
def evaluateShiftPressure (s : ShiftEnclosure.Layout) (ps : Layout s.chart.parameters) :
    TensorMap [ShiftEnclosure.Data s,Data ps,Vec s.chart.parameters,R0,Vec 3] Result :=
  pipeMaps (shiftPressureInput s) (evaluatePressure (s.centre.chart s.chart) ps)

/-- Read a single pressure field before multiplying by its parameter. -/
def evaluateShiftPressureField (s : ShiftEnclosure.Layout) (ps : Layout s.chart.parameters)
    (i : Fin (s.chart.parameters+1)) :
    TensorMap [ShiftEnclosure.Data s,Data ps,Vec s.chart.parameters,R0,Vec 3] Result :=
  let c := s.centre.chart s.chart
  pipeMaps (shiftPressureInput s) <|
    pipeMaps (pressurePoint c) (pressureFieldAt (evaluationLayout c) (ps.field i) (ps.offset i))

end AlpogeBuckmaster.Translation.PressureShape
