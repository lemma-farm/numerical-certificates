import Certificate.CertificateScalarsCandidate
import Certificate.Nontriviality

namespace AlpogeBuckmaster.Translation.CertificateScalarsSecants

open NumericalCertificates ComplexNode
open RowActuators (Layout)
open ShapeCandidate (Tests)
open private dataMap pull from Certificate.AppendBlock

abbrev Data (a : ℕ) := AppendBlock.Data a 8

def testArgs (s : Layout n) (P : TensorTy) : TensorMap (P :: Tests s) (ShiftEnclosure.Tests s.rowShift.shift) :=
  tensorMap [_w,ε,_r,_z,_v,q,σ,y,h] => yieldTensors [ε,q,σ,y,h]

def project (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s]) :
    TensorMap (Data a :: Tests s) (Nontriviality.Inputs s.rowShift.shift) :=
  let bounds := dataMap (AppendBlock.suffixMap a 8) (Tests s)
  let shape := (AppendBlock.prefixMap a 8).pipeMaps view
  let shift := dataMap (shape.pipeMaps (ShapeCandidate.shiftInput s)) (Tests s)
  bounds.pairMaps (shift.pairMaps (testArgs s (Data a)))

def extend (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) : Certificate (Data a) (Tests s) :=
  let args := AppendBlock.baseArgs a 8 (Tests s)
  ⟨pull args base.premise, (pull args base.conclusion).inter
    (Nontriviality.blockCheck s.rowShift.shift (project s view))⟩

end AlpogeBuckmaster.Translation.CertificateScalarsSecants
