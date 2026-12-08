import Certificate.AppendBlock
import Certificate.ShiftEnclosure
import Certificate.CertificateScalarsLocal

namespace AlpogeBuckmaster.Translation.AdjointInclusionCandidate

open NumericalCertificates RealNode

abbrev count (s : ShiftEnclosure.Layout) := s.chart.parameters

/-- Views of the original shift table, the certified actuator pair caps, and
the three adjoint charges. The inclusion test needs no new slots. -/
structure Layout (P : TensorTy) (s : ShiftEnclosure.Layout) where
  shift : TensorMap [P] [ShiftEnclosure.Data s]
  pairs : Fin (count s) → TensorMap [P] [Vec (count s)]
  quadratic : Fin (count s) → TensorMap [P] [R0]
  defect : Fin (count s) → TensorMap [P] [R0]
  offset : Fin (count s) → TensorMap [P] [R0]

private def common (s : ShiftEnclosure.Layout) (j : Fin (count s)) :
    TensorMap [ShiftEnclosure.Data s] [R0,R0,R0,R0] :=
  tensorMap [w] =>
    letTensor scale : R0 := ShiftEnclosure.readAt w (ShiftEnclosure.offScale s + j.val);
    letTensor radius : R0 := ShiftEnclosure.readAt w (ShiftEnclosure.offRadius s + j.val);
    letTensor size : R0 := ShiftEnclosure.readAt w ScalarField.sizeBound.column;
    letTensor mult : R0 := ShiftEnclosure.readAt w ScalarField.multiplierWeight.column;
    yieldTensors [scale,radius,size,mult]

private def args (s : ShiftEnclosure.Layout) (l : Layout P s) (j : Fin (count s))
    (ts : List TensorTy) :
    TensorMap (P :: R0 :: ts) [Vec (count s),R0,R0,R0,R0,R0,R0,R0,R0] :=
  let charges := (((l.pairs j).pairMaps (l.quadratic j)).pairMaps (l.defect j)).pairMaps (l.offset j)
  let values := charges.pairMaps (l.shift.pipeMaps (common s j))
  let head : TensorMap (P :: R0 :: ts) [P] := .ret (.cons .here .nil)
  (head.pipeMaps values).pairMaps (.ret (.cons (.next .here) .nil))

def row (s : ShiftEnclosure.Layout) (l : Layout P s)
    (j : Fin (count s)) (ts : List TensorTy) : Region P (R0 :: ts) :=
  ⟨[[]], (args s l j ts).pipeMaps (CertificateScalars.adjointInclusion (count s))⟩

/-- Add the inclusion check at every active row to the shared data. -/
def extend (s : ShiftEnclosure.Layout) (l : Layout P s)
    (base : Certificate P (R0 :: ts)) : Certificate P (R0 :: ts) :=
  let active := (List.finRange (count s)).filter s.adjoint
  ⟨base.premise, active.foldr (fun j r => (row s l j ts).inter r) base.conclusion⟩

end AlpogeBuckmaster.Translation.AdjointInclusionCandidate
