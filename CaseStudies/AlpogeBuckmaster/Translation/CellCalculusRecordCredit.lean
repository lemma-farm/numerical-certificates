import Translation.CreditEvalEnergy

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell

noncomputable section

private def read (f : TensorMap [P] [Q]) (w : Tensor P) : Tensor Q :=
  (f.eval (.cons w .nil)).get .here

abbrev scalarValue (s : Tensor R0) : ℝ := s (fun i => i.elim0)

/-- All dimensions and incidences are finite. The candidate supplies the
locations, physical test coefficients, and planar matrices. -/
structure PatchLayout (P : TensorTy) where
  label : ℤ × ℤ
  tests : ℕ
  segments : ℕ
  sideTests : Fin segments → ℕ
  dataCount : ℕ
  dataOf : Fin dataCount → (Σ i : Fin segments, Fin (sideTests i))
  dr : ℕ
  dz : ℕ
  knots : TensorMap [P] [Vec (segments + 1)]
  height : TensorMap [P] [R0]
  charge : TensorMap [P] [R0]
  testCoef : TensorMap [P] [CreditPatch.PhysicalTestCoefficients tests dr dz]
  sideCoef : ∀ i : Fin segments, TensorMap [P] [Mat (sideTests i) (dr + 3 + 1)]
  form : TensorMap [P] [Mat tests tests]
  inverse : TensorMap [P] [Mat tests tests]
  trace : TensorMap [P] [Mat tests dataCount]
  credit : TensorMap [P] [CMat dataCount dataCount]

/-- The paper's patch type carries dimensions together with values. Its shape
record supplies only the dimensions and incidences used by the decoder. -/
def PatchLayout.shape (l : PatchLayout P) : Bridge.CreditPatch where
  label := l.label
  inner := 0
  outer := 0
  height := 0
  charge := fun _ => 0
  chargeLower := 0
  chargeUpper := 0
  testCount := l.tests
  test := fun _ _ => 0
  testSlope := 0
  testForm := 0
  segmentCount := l.segments
  segment i := ⟨0, 0, 0, l.sideTests i, fun _ _ => 0⟩
  dataCount := l.dataCount
  dataOf := l.dataOf
  traceMap := 0
  credit := 0

def PatchLayout.tables (l : PatchLayout P) (w : Tensor P) :
    CreditPatch.PlanarTables l.shape l.dr l.dz where
  knots := read l.knots w
  height := scalarValue (read l.height w)
  charge := scalarValue (read l.charge w)
  tests := read l.testCoef w
  side i := read (l.sideCoef i) w
  form := read l.form w
  inverse := read l.inverse w
  trace := read l.trace w

def PatchLayout.creditData (l : PatchLayout P) (w : Tensor P) : Tensor (CMat l.dataCount l.dataCount) :=
  read l.credit w

def PatchLayout.decode (l : PatchLayout P) (w : Tensor P) : Bridge.CreditPatch :=
  (l.tables w).decode (l.creditData w)

theorem PatchLayout.credit_eq (l : PatchLayout P) (w : Tensor P) (i j : Fin l.dataCount) :
    (l.decode w).credit i j = l.creditData w (pairCoord i j) := rfl

theorem PatchLayout.valid (l : PatchLayout P) (w : Tensor P)
    (h : CreditPatch.PlanarChecks (l.tables w) (l.creditData w)) :
    Bridge.IsCreditPatch (l.decode w) :=
  (l.tables w).isCreditPatch (l.creditData w) h

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
