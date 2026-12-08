import Certificate.AppendBlock
import Certificate.CellConstants
import Certificate.ScaledReference

namespace AlpogeBuckmaster.Translation.GivenCandidate
open NumericalCertificates
open RowActuators (Layout)
open private pull from Certificate.AppendBlock

abbrev chart (s : Layout n) := ShiftEnclosure.refC s.rowShift.shift
abbrev members (s : Layout n) := s.rowShift.shift.refMembers
abbrev cellWidth (s : Layout n) := (ShapeCandidate.Data s).shape.head!
abbrev scaledWidth (s : Layout n) := (ScaledReference.Data (chart s) (members s)).shape.head!
abbrev Data (s : Layout n) := AppendBlock.Data (cellWidth s) (scaledWidth s)
abbrev Tests (s : Layout n) := ShapeCandidate.Tests s

def referenceInput (s : Layout n) : TensorMap [Data s] [ProfileField.Data (chart s) (members s)] :=
  ((AppendBlock.prefixMap (cellWidth s) (scaledWidth s)).pipeMaps (ShapeCandidate.shiftInput s)).pipeMaps
    (tensorMap [w] =>
      letTensor ref : ProfileField.Data (chart s) (members s) :=
        ShiftEnclosure.slice w (ShiftEnclosure.offRef s.rowShift.shift);
      yieldTensors [ref])

def referenceArgs (s : Layout n) :
    TensorMap (Data s :: Tests s) [ProfileField.Data (chart s) (members s), ScaledReference.Data (chart s) (members s), R0] :=
  let keep : TensorMap (Data s :: Tests s) [Data s] := .ret (.cons .here .nil)
  (keep.pipeMaps (referenceInput s)).pairMaps (AppendBlock.blockArgs (cellWidth s) (scaledWidth s) (Tests s).tail)

/-- The packed scaled jets are checked against the ordinary reference block
already used by the cell, shift and frequency checks. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) :=
  let base := CellConstants.certificate s
  let args := AppendBlock.baseArgs (cellWidth s) (scaledWidth s) (Tests s)
  ⟨pull args base.premise,
    (pull args base.conclusion).inter (pull (referenceArgs s) (ScaledReference.region (chart s) (members s)))⟩

end AlpogeBuckmaster.Translation.GivenCandidate
