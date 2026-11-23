import Certificate.AdjointLinks
import Certificate.PotentialEntries

namespace AlpogeBuckmaster.Translation.PotentialLinks

open NumericalCertificates
open private liftRefs inputRefs from NumericalCertificates.DSL
open private dataMap pull from Certificate.AppendBlock

/-- The link block and potential tables are drawn from one candidate. The
potential checker receives its mesh and active set from the link layout. -/
structure Layout (P : TensorTy) (n : ℕ) where
  base : AdjointCandidate.Layout n
  links : TensorMap [P] [AdjointLinks.Data base]
  tables : PotentialEntry.Tables P n (AdjointLinks.parameters base)

abbrev Tests (s : Layout P n) := AdjointLinks.Tests s.base

def linkPrefix (s : AdjointCandidate.Layout n) :
    TensorMap [AdjointLinks.Data s] [AdjointCandidate.Data s] :=
  AppendBlock.prefixMap (AdjointLinks.prefixWidth s)
    (AdjointLinks.coefficientWidth (AdjointLinks.parameters s))

def walls (s : Layout P n) : TensorMap [P] [CellMesh.Data n] :=
  let b := s.base
  s.links.pipeMaps ((linkPrefix b).pipeMaps ((AdjointCandidate.baseInput b).pipeMaps
    ((ShapeCandidate.baseInput b.base).pipeMaps (RowActuators.walls b.base))))

def potentialLayout (s : Layout P n) : PotentialEntry.Layout P n (AdjointLinks.parameters s.base) where
  toTables := s.tables
  active := Finset.univ.filter (fun i => s.base.base.rowShift.shift.adjoint i = true)
  mesh := s.base.base.rowShift.mesh
  walls := walls s

def baseArgs (s : Layout P n) : TensorMap (P :: Tests s) (AdjointLinks.Data s.base :: Tests s) :=
  (dataMap s.links (Tests s)).pairMaps (.ret (liftRefs _ (inputRefs (Tests s))))

def potentialArgs (s : Layout P n) : TensorMap (P :: Tests s) [P, R0] :=
  .ret (.cons .here (.cons (.next .here) .nil))

def certificate (s : Layout P n) : Certificate P (Tests s) :=
  let base := AdjointLinks.certificate s.base
  let potential := PotentialEntry.certificate (potentialLayout s)
  ⟨pull (baseArgs s) base.premise,
    (pull (baseArgs s) base.conclusion).inter (pull (potentialArgs s) potential.conclusion)⟩

end AlpogeBuckmaster.Translation.PotentialLinks
