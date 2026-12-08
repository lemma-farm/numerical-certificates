import Certificate.AppendBlock
import Certificate.CertificateScalarsLocal
import Certificate.ShapeCandidate

namespace AlpogeBuckmaster.Translation.DefectBudgetCandidate
open NumericalCertificates RealNode ComplexNode
open private dataMap pull from Certificate.AppendBlock

abbrev Data (a : ℕ) := AppendBlock.Data a 2
abbrev arity (s : RowActuators.Layout n) := s.rowShift.shift.chart.parameters

def shiftInput (s : RowActuators.Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s]) :
    TensorMap [Data a] [ShiftEnclosure.Data s.rowShift.shift] :=
  ((AppendBlock.prefixMap a 2).pipeMaps view).pipeMaps (ShapeCandidate.shiftInput s)

def prepare (s : RowActuators.Layout n) :
    TensorMap [Vec 2, R0, ShiftEnclosure.Data s.rowShift.shift]
      [R0, R0, R0, Vec (arity s), R0, R0, R0, R0, R0, R0] :=
  tensorMap [caps, ε, shift] =>
    letTensor defect : R0 := ShiftEnclosure.readAt caps 0;
    letTensor rows : R0 := ShiftEnclosure.readAt caps 1;
    letTensor defectMax : R0 := ShiftEnclosure.readAt shift ScalarField.defectMax.column;
    letTensor targetGap : Vec (arity s) := ∑ᵀ (i) over [] => 0;
    letTensor cL2 : R0 := ShiftEnclosure.readAt shift ScalarField.coerciveL2.column;
    letTensor cPin : R0 := ShiftEnclosure.readAt shift ScalarField.coercivePin.column;
    letTensor row : R0 := ShiftEnclosure.readAt shift ScalarField.rowBound.column;
    letTensor gap : R0 := ShiftEnclosure.readAt shift ScalarField.gapSize.column;
    letTensor size : R0 := ShiftEnclosure.readAt shift ScalarField.sizeBound.column;
    yieldTensors [defect, rows, defectMax, targetGap, cL2, cPin, row, gap, size, ε]

def args (s : RowActuators.Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (ts : List TensorTy) :
    TensorMap (Data a :: R0 :: ts) [R0, R0, R0, Vec (arity s), R0, R0, R0, R0, R0, R0] :=
  ((AppendBlock.blockArgs a 2 ts).pairMaps (dataMap (shiftInput s view) (R0 :: ts))).pipeMaps (prepare s)

def budgetCheck (s : RowActuators.Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (ts : List TensorTy) : Region (Data a) (R0 :: ts) :=
  ⟨[[], [], [], []], (args s view ts).pipeMaps (CertificateScalars.defectSize (arity s))⟩

/-- The uniform defect and row caps occupy a two-entry suffix. The tests read
the remaining scalars from the existing shape prefix. -/
def extend (s : RowActuators.Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (R0 :: ts)) : Certificate (Data a) (R0 :: ts) where
  premise := pull (AppendBlock.baseArgs a 2 _) base.premise
  conclusion := (pull (AppendBlock.baseArgs a 2 _) base.conclusion).inter (budgetCheck s view ts)

end AlpogeBuckmaster.Translation.DefectBudgetCandidate
