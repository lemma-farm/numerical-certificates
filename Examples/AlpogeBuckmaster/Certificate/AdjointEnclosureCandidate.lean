import Certificate.AdjointEnclosure
import Certificate.AdjointEnclosurePack

namespace AlpogeBuckmaster.Translation.AdjointEnclosureCandidate
open NumericalCertificates RealNode ComplexNode
open AdjointEnclosure (Layout Tests)
open private dataMap pull from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL

abbrev Data (s : Layout n) (a : ℕ) := AppendBlock.Data a (AdjointEnclosure.blockWidth s)

/-- Assemble the checked field view of the prefix and the new radial suffix. -/
def enclosureInput (s : Layout n) (view : TensorMap [CVec a] [AdjointCandidate.Data s.base]) :
    TensorMap [Data s a] [AdjointEnclosure.Data s] :=
  let width := AdjointEnclosure.blockWidth s
  let head := (AppendBlock.prefixMap a width).pipeMaps view
  (head.pairMaps (AppendBlock.suffixMap a width)).pipeMaps (AdjointEnclosure.pack (AdjointEnclosure.headWidth s) width)

def enclosureArgs (s : Layout n) (view : TensorMap [CVec a] [AdjointCandidate.Data s.base]) :
    TensorMap (Data s a :: Tests s) (AdjointEnclosure.Data s :: Tests s) :=
  (dataMap (enclosureInput s view) (Tests s)).pairMaps (.ret (liftRefs _ (inputRefs (Tests s))))

/-- Attach the adjoint bounds to any checked candidate with the shared
adjoint view. All of the original test inputs are retained. -/
def extend (s : Layout n) (base : Certificate (CVec a) (Tests s))
    (view : TensorMap [CVec a] [AdjointCandidate.Data s.base]) : Certificate (Data s a) (Tests s) :=
  let args := AppendBlock.baseArgs a (AdjointEnclosure.blockWidth s) (Tests s)
  ⟨pull args base.premise, (pull args base.conclusion).inter
    (pull (enclosureArgs s view) (AdjointEnclosure.enclosureChecks s))⟩

end AlpogeBuckmaster.Translation.AdjointEnclosureCandidate
