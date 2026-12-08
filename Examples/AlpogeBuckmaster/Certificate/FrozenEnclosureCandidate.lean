import Certificate.FrozenEnclosure
import Certificate.LinkedPotentials
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.FrozenEnclosureCandidate
open NumericalCertificates RealNode ComplexNode
open InstantiationCandidate (Layout Tests)
open private pull from Certificate.AppendBlock
open private inputRefs liftRefs from NumericalCertificates.DSL

abbrev shiftLayout (s : Layout n) := s.base.base.rowShift.shift
abbrev blockWidth (s : Layout n) := 2 + ((shiftLayout s).shells + 2)
abbrev Data (s : Layout n) (a : ℕ) := AppendBlock.Data a (blockWidth s)

def padPrefix (out : ℕ) (a : Slot Γ (Vec m)) : Step Γ (Vec out) :=
  ∑ᵀ (i) over [a[j] as x] => δ[j,i]*x

def padSuffix (out m : ℕ) (b : Slot Γ (Vec n)) : Step Γ (Vec out) :=
  ∑ᵀ (i) over [b[j] as x] => δ[.integer m+j,i]*x

def addVectors (a b : Slot Γ (Vec m)) : Step Γ (Vec m) :=
  ∑ᵀ (i) over [a[i],b[i]] => a+b

def join (m n width : ℕ) : TensorMap [Vec m, Vec n] [Vec width] :=
  tensorMap [a,b] =>
    letTensor lo : Vec width := padPrefix width a;
    letTensor hi : Vec width := padSuffix width m b;
    letTensor out : Vec width := addVectors lo hi;
    yieldTensors [out]

/-- The frozen tests retain the time, point, displacement seed and slack
already used by the instantiation certificate. -/
def samples (s : Layout n) : TensorMap (Tests s) FrozenEnclosure.Tests :=
  tensorMap [ε,_r,_z,_v,_q,σ,y,h] => yieldTensors [ε,σ,y,h]

/-- Assemble the frozen view with the original shift block and only the new
two numbers and radial heights from the appended real suffix. -/
def frozenView (s : Layout n) (view : TensorMap [CVec a] [ShiftEnclosure.Data (shiftLayout s)]) :
    TensorMap [Data s a] [FrozenEnclosure.Data (shiftLayout s)] :=
  let left := (AppendBlock.prefixMap a (blockWidth s)).pipeMaps view
  let suffix := AppendBlock.suffixMap a (blockWidth s)
  (left.pairMaps suffix).pipeMaps (join (FrozenEnclosure.shiftWidth (shiftLayout s))
    (blockWidth s) (FrozenEnclosure.Data (shiftLayout s)).shape.head!)

def frozenArgs (s : Layout n) (view : TensorMap [CVec a] [ShiftEnclosure.Data (shiftLayout s)]) :
    TensorMap (Data s a :: Tests s) (FrozenEnclosure.Data (shiftLayout s) :: FrozenEnclosure.Tests) :=
  let keep : TensorMap (Data s a :: Tests s) [Data s a] := .ret (.cons .here .nil)
  let tests : TensorMap (Data s a :: Tests s) (Tests s) := .ret (liftRefs _ (inputRefs _))
  (keep.pipeMaps (frozenView s view)).pairMaps (tests.pipeMaps (samples s))

/-- Extend any instantiation candidate that supplies a shift-table view. -/
def extend (s : Layout n) (base : Certificate (CVec a) (Tests s))
    (view : TensorMap [CVec a] [ShiftEnclosure.Data (shiftLayout s)]) :
    Certificate (Data s a) (Tests s) :=
  let root := AppendBlock.baseArgs a (blockWidth s) (Tests s)
  ⟨pull root base.premise,
    (pull root base.conclusion).inter
      (pull (frozenArgs s view) (FrozenEnclosure.certificate (shiftLayout s)).conclusion)⟩

abbrev potentialsWidth (s : LinkedPotentials.Layout n) := (LinkedPotentials.Data s).shape.head!
abbrev CandidateData (s : LinkedPotentials.Layout n) := Data s.base (potentialsWidth s)

/-- Follow the existing potential, reduction and instantiation prefixes to
the shared shift table. -/
def potentialsShiftInput (s : LinkedPotentials.Layout n) :
    TensorMap [LinkedPotentials.Data s] [ShiftEnclosure.Data (shiftLayout s.base)] :=
  let b := s.base
  (AppendBlock.prefixMap (LinkedPotentials.width s) s.extraWidth).pipeMaps <|
  (AppendBlock.prefixMap (ReductionCandidate.width b) (ReductionCandidate.linksWidth b)).pipeMaps <|
  (ReferenceInstantiation.baseInput b).pipeMaps <|
  (AppendBlock.prefixMap (InstantiationCandidate.width b) (InstantiationCandidate.pressureWidth b)).pipeMaps <|
  (AdjointCandidate.baseInput b.base).pipeMaps (ShapeCandidate.shiftInput b.base.base)

def certificate (s : LinkedPotentials.Layout n) : Certificate (CandidateData s) (Tests s.base) :=
  extend s.base (LinkedPotentials.certificate s) (potentialsShiftInput s)

end AlpogeBuckmaster.Translation.FrozenEnclosureCandidate
