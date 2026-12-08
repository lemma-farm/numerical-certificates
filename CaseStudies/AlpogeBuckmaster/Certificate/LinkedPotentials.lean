import Certificate.ReductionCandidate
import Certificate.PotentialEntries

namespace AlpogeBuckmaster.Translation.LinkedPotentials
open NumericalCertificates
open private pull from Certificate.AppendBlock

structure Layout (n : ℕ) where
  base : InstantiationCandidate.Layout n
  extraWidth : ℕ
  tables : PotentialEntry.Tables (AppendBlock.Data (ReductionCandidate.Data base).shape.head! extraWidth)
    n (ReductionCandidate.parameters base)

abbrev parameters (s : Layout n) := ReductionCandidate.parameters s.base
abbrev width (s : Layout n) := (ReductionCandidate.Data s.base).shape.head!
abbrev Data (s : Layout n) := AppendBlock.Data (width s) s.extraWidth
abbrev Tests (s : Layout n) := ReferenceInstantiation.Tests s.base

/-- The potential cell polynomials use the existing physical mesh walls. -/
def walls (s : Layout n) : TensorMap [Data s] [CellMesh.Data n] :=
  let b := s.base
  let reduction : TensorMap [Data s] [ReductionCandidate.Data b] := AppendBlock.prefixMap (width s) s.extraWidth
  let reference : TensorMap [ReductionCandidate.Data b] [ReferenceInstantiation.Data b] :=
    AppendBlock.prefixMap (ReductionCandidate.width b) (ReductionCandidate.linksWidth b)
  let instantiation : TensorMap [ReferenceInstantiation.Data b] [InstantiationCandidate.Data b] :=
    ReferenceInstantiation.baseInput b
  let adjoint : TensorMap [InstantiationCandidate.Data b] [AdjointCandidate.Data b.base] :=
    AppendBlock.prefixMap (InstantiationCandidate.width b) (InstantiationCandidate.pressureWidth b)
  reduction.pipeMaps <| reference.pipeMaps <| instantiation.pipeMaps <| adjoint.pipeMaps <|
    (AdjointCandidate.baseInput b.base).pipeMaps <|
    (ShapeCandidate.baseInput b.base.base).pipeMaps (RowActuators.walls b.base.base)

def potentialLayout (s : Layout n) : PotentialEntry.Layout (Data s) n (parameters s) where
  toTables := s.tables
  mesh := s.base.base.base.rowShift.mesh
  active := Finset.univ.filter (fun i => s.base.base.base.rowShift.shift.adjoint i = true)
  walls := walls s

def potentialArgs (s : Layout n) : TensorMap (Data s :: Tests s) [Data s,R0] :=
  .ret (.cons .here (.cons (.next .here) .nil))

/-- The potential and pin tests use the same witness and slack as the
linked reduction candidate. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) :=
  let base := ReductionCandidate.certificate s.base
  let args := AppendBlock.baseArgs (width s) s.extraWidth (Tests s)
  let potential := PotentialEntry.certificate (potentialLayout s)
  ⟨pull args base.premise,
    (pull args base.conclusion).inter (pull (potentialArgs s) potential.conclusion)⟩

end AlpogeBuckmaster.Translation.LinkedPotentials
