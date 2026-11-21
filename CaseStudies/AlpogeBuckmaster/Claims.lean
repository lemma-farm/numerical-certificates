module
public import PaperDefinitions
@[expose] public section

/-! Numerical assertions of Alpöge and Buckmaster, 20 November 2026.
The seven inputs have the authors' types. The fifteen field signatures below are
from their StatementDefs module. The equivalence checks the inventory in both directions.
The assertion that a particular tuple passes is a proposition awaiting data. -/

namespace AlpogeBuckmaster

open Breakdown Breakdown.CertCell Breakdown.CellLayerSystem

/-- The parameter count, the cell-class type, and the two mode counts are implicit
in the seven data objects of the authors' statement. -/
structure Inputs where
  k : ℕ
  C : Type
  nE : ℕ
  nM : ℕ
  D : CellLayerData k C nE nM
  X : Instance.InstanceData k C nE nM
  R : CellCalculus.CellCalculusEntry D
  T : TreeEntry D R
  Y : CellLayerEntries D R T
  N : CoerciveNumbers
  B : ReductionEntries k

/-- Appendix B, grouped in the order of the formal statement. -/
structure Checks {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
    (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k) : Prop where
  cell : CellHypothesis D X R T N.globalError
  shape_valueSets : GivenShape.ShapeValuesFacts D
  entry_conditions : CellLayerEntryConditions D R T N.globalError Y
  enclosure_numbers : ∀ q ∈ D.cert.params, InstanceSplit.EnclosureAdmissibleClauses (D.pieces q) (D.cert.period q)
    (D.bounds q) D.given D.givenHess N.epsSup N.epsGradSup N.ratio
  coerciveL2_ge : Real.sqrt ((1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight) ^ 2 / D.coercivity
    + N.ratio / (D.pieces 0).cμ) / Real.sqrt D.coercivity ≤ D.cert.coerciveL2
  coercivePin_ge : Real.sqrt (D.pinWeight / D.coercivity) ≤ D.cert.coercivePin
  certificate : CertificateClauses D.cert
  instantiation : CellReduction.Instantiation.InstantiationBounded D B.profile B.pressure B.adjointFields
  offset_expansion : CellReduction.Instantiation.IsOffsetExpansionEntry D B.profile B.pressure B.adjointFields B.offset
  shift_numbers : ShiftNumbersBounded D B.profile B.shift
  frozen_form : CertReduction.FrozenFormBounded D.cert B.modelForm
  adjoint_quadratic : CertReduction.AdjointQuadraticBounded D.cert B.adjointQuad
  adjoint_links : CellReduction.Instantiation.AdjointEntryLinks D B.profile B.adjointFields B.offset B.adjointDefect
  potential_entries : PotentialEntriesBounded D B.potentials B.adjointDefect
  adjoint_defect : ∀ j ∈ D.cert.adjointSet, AdjointDefect.AdjointDefectBounded D.cert j (B.adjointDefect j)

theorem checks_iff (s : Inputs) :
    Checks s.D s.X s.R s.T s.Y s.N s.B ↔ CellSystemCondition s.D s.X s.R s.T s.Y s.N s.B := by
  constructor <;> intro h <;> exact ⟨h.cell,
    h.shape_valueSets,
    h.entry_conditions,
    h.enclosure_numbers,
    h.coerciveL2_ge,
    h.coercivePin_ge,
    h.certificate,
    h.instantiation,
    h.offset_expansion,
    h.shift_numbers,
    h.frozen_form,
    h.adjoint_quadratic,
    h.adjoint_links,
    h.potential_entries,
    h.adjoint_defect⟩

/-- Statement about a specified decoded certificate. -/
def Passes (s : Inputs) : Prop := Checks s.D s.X s.R s.T s.Y s.N s.B

/-- The existential mathematical content of the numerical claim for the reported
19-fold example. Its mesh, dimensions and all seven data components share one witness. -/
def ReportedExistence : Prop := ∃ s : Inputs, s.D.azimuthOrder = 19 ∧ Passes s

/-- Decimal consequences quoted after Proposition B.14, expressed as exact rationals. -/
def ReportedScalarBounds (s : Inputs) : Prop :=
  let d := s.D.cert
  50 / 3 ≤ d.coerciveL2 ∧ 8164 / 100 < d.rowBound ∧ 129 < d.coercivePin ∧
  983 / 10 < d.coerciveTotal ∧ d.supBound < 1695 / 100000 ∧ d.sizeBound < 75 / 10000

end AlpogeBuckmaster
