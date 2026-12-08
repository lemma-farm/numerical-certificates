import Translation.CellReductionCreditNativeRecord

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode EnergyLeaf Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open CellCalculusRecord (FiniteLayout NativeVar project)
noncomputable section

variable {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k}

private abbrev rawOwner (l : FiniteLayout Q shift k) (j : Fin l.patchCount)
    (r : Fin (l.patch j).dataCount) := l.creditOwner j r

private abbrev rawLabel (l : FiniteLayout Q shift k) (j : Fin l.patchCount)
    (r : Fin (l.patch j).dataCount) := (l.creditCoord j r).1.1

abbrev rawLayout (l : FiniteLayout Q shift k) (j : Fin l.patchCount) (r : Fin (l.patch j).dataCount) :=
  CellCalculusLayout.layout shift (fun _ => 0) (rawOwner l j r) (rawLabel l j r)

private def rawMode (l : FiniteLayout Q shift k) (j : Fin l.patchCount) (r : Fin (l.patch j).dataCount) :
    (rawLayout l j r).modes :=
  ⟨(rawLabel l j r).1,Finset.mem_singleton_self _⟩

/-- A source is a side/test incidence and a fixed projection of an unweighted
coefficient basis. The mode and leaf-row comparison are computed. -/
structure StaticDatum (l : FiniteLayout Q shift k) (j : Fin l.patchCount) (r : Fin (l.patch j).dataCount) where
  face : Fin (rawLayout l j r).segCount
  test : Fin ((rawLayout l j r).degSide+2)
  degree : ℕ
  stored : test.val < degree+1
  fits : test.val+1 ≤ (l.patch j).dr+4
  basis : TensorMap [Q] [BasisCoefficients degree]

private def rawSource (a : StaticDatum l j r) : (rawLayout l j r).Datum :=
  CellDatum.sideVelocity (rawMode l j r) a.face 2 a.test

private def rawTarget (l : FiniteLayout Q shift k) (j : Fin l.patchCount) (r : Fin (l.patch j).dataCount) :
    (rawLayout l j r).Datum := (l.creditCoord j r).2

private def datumID (l : FiniteLayout Q shift k) (j : Fin l.patchCount) (r : Fin (l.patch j).dataCount) :
    (rawLayout l j r).Datum ↪ Fin (l.rowCount (rawOwner l j r)) where
  toFun x := l.cellRow (rawOwner l j r) (.inl (.inl ⟨(l.creditCoord j r).1,x⟩))
  inj' := by
    intro x y eq
    have h := (l.cellRow (rawOwner l j r)).injective eq
    simpa using h

def StaticDatum.native (a : StaticDatum l j r) : NativeDatum Q (l.patch j) where
  tag := CellCalculusLayout.sideTag (shift.mesh.cells (rawOwner l j r)).axis a.face
  degree := a.degree
  row := ⟨a.test.val,a.stored⟩
  fits := a.fits
  basis := a.basis
  harmonic := decide (labelHarmonic shift.rows.azimuthOrder (rawLabel l j r) = (l.patch j).label)
  mode := true
  coordinate := decide (datumID l j r (rawTarget l j r) = datumID l j r (rawSource a))

structure StaticProgram (l : FiniteLayout Q shift k) (t g : ℕ) where
  testFits : ∀ j : Fin l.patchCount, (l.patch j).tests ≤ t
  dataFits : ∀ j : Fin l.patchCount, (l.patch j).dataCount ≤ g
  cover : Fin l.patchCount → CoverProgram Q n
  datum : ∀ j : Fin l.patchCount, ∀ r : Fin (l.patch j).dataCount, StaticDatum l j r

def StaticProgram.native (a : StaticProgram l t g) : NativeProgram l t g :=
  ⟨a.testFits,a.dataFits,a.cover,fun j r => (a.datum j r).native⟩

/-- Static dimensions and addresses compile the entire credit program. -/
def StaticProgram.certificate (a : StaticProgram l t g) : Certificate Q (NativeTests t g) :=
  a.native.certificate

/-- Add credit queries to another certificate on the common parent. -/
def StaticProgram.withParent (a : StaticProgram l t g) (cellView : TensorMap [P] [Q])
    (base : Certificate P ts) : Certificate P (CellReduction.JointTests ts (NativeTests t g)) :=
  CellReduction.join (CellReduction.identityView P) cellView base a.certificate

def StaticProgram.baseWitness (a : StaticProgram l t g) (cellView : TensorMap [P] [Q])
    (base : Certificate P ts) (w : (a.withParent cellView base).witness) : base.witness :=
  CellReduction.firstWitness _ _ _ _ w

def StaticProgram.creditWitness (a : StaticProgram l t g) (cellView : TensorMap [P] [Q])
    (base : Certificate P ts) (w : (a.withParent cellView base).witness) : a.certificate.witness :=
  CellReduction.lastWitness _ _ _ _ w

@[simp] theorem StaticProgram.creditWitness_val (a : StaticProgram l t g) (cellView : TensorMap [P] [Q])
    (base : Certificate P ts) (w : (a.withParent cellView base).witness) :
    (a.creditWitness cellView base w).val = project cellView w.val := rfl

@[simp] theorem StaticProgram.baseWitness_val (a : StaticProgram l t g) (cellView : TensorMap [P] [Q])
    (base : Certificate P ts) (w : (a.withParent cellView base).witness) :
    (a.baseWitness cellView base w).val = w.val := rfl

end
end AlpogeBuckmaster.Translation.CellReductionCredit
