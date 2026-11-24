import Translation.TreeRowNativePartChecks
import Translation.TreeRowNativeNormalAddress
import Translation.TreeRowNativeFluxAddress
import Translation.TreeGaugeNativeLayout

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode EnergyLeaf
open Breakdown.CellCert.CellFormula
open TreeCandidate.Program
open TreeRowReason (EvaluationChoice)
open CellCalculusRecord (FiniteLayout NativeVar)
open private nativeLayout from Translation.TreeRowNativeNormalAddress
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}
variable {P : TensorTy} {K : Fin n} {a : NativeVar shift K}

/-- The normal-row address and test degree are fixed before reading the tensor. -/
structure NormalPlan (P : TensorTy) (shift : RowShift.Layout n) (K : Fin n)
    (a : NativeVar shift K) (degree : ℕ) where
  address : NormalAddress shift K a
  shape : a.2 = CellDatum.sideGradient address.mode address.side
    (if address.radial then 0 else 2) address.degree
  bound : degree + 1 ≤ (nativeLayout shift K a).degSide + 2
  basis : Values P (BasisCoefficients (max (nativeLayout shift K a).degSide degree))

/-- Finite key addresses and basis views for an installed split row. -/
structure SplitPlan (p : TreeCandidate.Static.Plan l) (P : TensorTy) (K : Fin n) (a : NativeVar shift K)
    (t : SplitCode p.slaved p.keys) where
  origin : Fin p.keys
  shape : KeyShape
  radial : Bool
  basisDegree : ℕ
  degree : Fin (basisDegree + 1)
  basis : Values P (BasisCoefficients basisDegree)
  testKey : Fin t.tiles → Fin p.keys
  testAddress : ∀ i, t.test i = .dictionary (testKey i)
  testDegree : ℕ
  testFits : max t.degree 1 ≤ testDegree
  testBasis : Fin p.keys → Values P (BasisCoefficients testDegree)
  used : Fin t.tiles → Fin (t.degree + 1) → Bool
  retained : Fin t.tiles → Fin (t.degree + 1) → Fin p.keys
  part : Fin t.tiles → Fin (t.degree + 1) → Bool → PartCode p
  endpoint : Fin t.tiles → Fin 2 → Bool → PartCode p

def Code.splitSources {code : Code p K a} {t : SplitCode p.slaved p.keys}
    (data : code.Sources P) (tag : code = .split t) :
    SplitSources P t.tiles t.testRows t.testPowers (t.degree + 1) :=
  cast (congrArg (fun c => c.Sources P) tag) data

/-- Every flux input is a finite address or a view of the parent tensor. -/
structure FluxPlan (p : TreeCandidate.Static.Plan l) (P : TensorTy) (K : Fin n) (a : NativeVar shift K) where
  face : FluxAddress shift K a
  basis : Values P (BasisCoefficients 1)
  conjugate : Bool
  ends : Fin 2 → Parts p.slaved
  part : Fin 2 → Bool → PartCode p

def FluxPlan.choice (f : FluxPlan p P K a) : EvaluationChoice :=
  if f.conjugate then .conjugate else .direct

def FluxPlan.label (f : FluxPlan p P K a) : ℤ × ℤ :=
  if f.conjugate then -a.1.1 else a.1.1

variable {l : FiniteLayout P shift k} {p : TreeCandidate.Static.Plan l}
  {q : TreeCandidate.Static.KeyTable P shift p.keys}

/-- Static choices for the selected row reason, indexed by the same datum and code
that the native row decoder uses. -/
inductive ReasonReplayData (z : Plan p) (g : TreeGaugePhysical.NativeLayout p q)
    (K : Fin n) (b : NativeVar shift K)
  | key (choice : EvaluationChoice) (parts : Parts p.slaved) (addresses : PartCode p × PartCode p)
      (tag : z.reason K b = .key choice parts)
  | split (t : SplitCode p.slaved p.keys) (f : SplitPlan p P K b t)
      (origin : f.origin = g.address K b) (tag : z.reason K b = .split t)
  | flux (f : FluxPlan p P K b) (tag : z.reason K b = .flux f.choice f.ends)
  | derived (count : ℕ) (order : NativeRel shift K b ≃ Fin count)
      (used : Finset (NativeRel shift K b)) (tag : z.reason K b = .derived count order used)
  | normal (degree : ℕ) (f : NormalPlan P shift K b degree) (tag : z.reason K b = .normal degree)
  | leaf (conj : Bool) (source : NativeVar shift K) (parts : Parts p.slaved)
      (tag : z.reason K b = .leaf conj source parts)
  | unused (tag : z.reason K b = .unused)

end
end AlpogeBuckmaster.Translation.TreeRowNative
