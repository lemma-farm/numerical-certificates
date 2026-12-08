import Certificate.GivenCandidate
import Certificate.InstantiationCandidate

namespace AlpogeBuckmaster.Translation.ReferenceInstantiation
open NumericalCertificates
open InstantiationCandidate (Layout)
open private pull from Certificate.AppendBlock

abbrev rowLayout (s : Layout n) := s.base.base
abbrev chart (s : Layout n) := GivenCandidate.chart (rowLayout s)
abbrev members (s : Layout n) := GivenCandidate.members (rowLayout s)
abbrev width (s : Layout n) := (InstantiationCandidate.Data s).shape.head!
abbrev scaledWidth (s : Layout n) := (ScaledReference.Data (chart s) (members s)).shape.head!
abbrev Data (s : Layout n) := AppendBlock.Data (width s) (scaledWidth s)
abbrev Tests (s : Layout n) := InstantiationCandidate.Tests s

abbrev baseInput (s : Layout n) := AppendBlock.prefixMap (width s) (scaledWidth s)

/-- Follow the same prefixes as the instantiation decoder before reading the
ordinary reference from the shift table. -/
def referenceInput (s : Layout n) : TensorMap [Data s] [ProfileField.Data (chart s) (members s)] :=
  (baseInput s).pipeMaps <|
    (AppendBlock.prefixMap (InstantiationCandidate.width s) (InstantiationCandidate.pressureWidth s)).pipeMaps <|
    (AdjointCandidate.baseInput s.base).pipeMaps <|
    (ShapeCandidate.shiftInput (rowLayout s)).pipeMaps <| tensorMap [w] =>
      letTensor ref : ProfileField.Data (chart s) (members s) := ShiftEnclosure.slice w (ShiftEnclosure.offRef (rowLayout s).rowShift.shift);
      yieldTensors [ref]

def referenceArgs (s : Layout n) :
    TensorMap (Data s :: Tests s) [ProfileField.Data (chart s) (members s), ScaledReference.Data (chart s) (members s), R0] :=
  let keep : TensorMap (Data s :: Tests s) [Data s] := .ret (.cons .here .nil)
  (keep.pipeMaps (referenceInput s)).pairMaps (AppendBlock.blockArgs (width s) (scaledWidth s) (Tests s).tail)

/-- Add the scaled jets while sharing the ordinary reference, pressure,
adjoint and velocity blocks and the same test inputs. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) :=
  let base := InstantiationCandidate.certificate s
  let args := AppendBlock.baseArgs (width s) (scaledWidth s) (Tests s)
  ⟨pull args base.premise,
    (pull args base.conclusion).inter (pull (referenceArgs s) (ScaledReference.region (chart s) (members s)))⟩

end AlpogeBuckmaster.Translation.ReferenceInstantiation
