import Translation.TreeCandidateKeyColumns
import Translation.TreeGaugeFaceInputs
import Translation.TreeGaugePressureViews

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode EnergyLeaf Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open TreeCandidate TreeCandidate.Static TreeCandidate.Program
open CellCalculusRecord (NativeVar)
open private selectedRow from Translation.CellReductionCreditNativeDatum
open private pad from Translation.TreeGaugeFaceRow
open private zeroScalar zeroVector from Translation.TreeGaugeFaceInputs
noncomputable section

set_option maxHeartbeats 650000

variable {s : RowShift.Layout n}

/-- The pressure constructor's mode, orientation, and polynomial degree are
static for both native datum addresses and standalone dictionary faces. -/
private def pressureCode : KeySource P s → Option (ℤ × Bool × ℕ)
  | .pressure mode radial _ d => some (mode,radial,d)
  | .datum K a =>
    match a.2 with
    | .inr (.inr (.inr (.inr (.inl q)))) =>
      some (q.1, decide ((CellCalculusLayout.sideTag (s.mesh.cells K).axis q.2.1).val < 2),q.2.2.val)
    | _ => none
  | _ => none

private def paperCode : SkeletonKey → Option (ℤ × Bool × ℕ)
  | .pressure mode radial _ _ _ _ d => some (mode,radial,d)
  | _ => none

/-- Share a single unweighted coefficient table for each pressure key; all
interval bounds are read directly from that key's original projection. -/
structure BasisSources (q : KeyTable P s keys) where
  degree : ℕ
  fits : ∀ i, ((pressureCode (q.dictionary i)).map fun p => p.2.2).getD 0 ≤ degree
  coefficients : Fin keys → Values P (BasisCoefficients degree)

variable {q : KeyTable P s keys}

def active (q : KeyTable P s keys) (a : Address keys) : Bool :=
  ((a.2.bind fun i => pressureCode (q.dictionary i)).map fun p => decide (p.1 = 0)).getD false

def radial (q : KeyTable P s keys) (a : Address keys) : Bool :=
  ((a.2.bind fun i => pressureCode (q.dictionary i)).map fun p => p.2.1).getD false

private def keyAt (q : KeyTable P s keys) (a : Address keys) : KeySource P s :=
  (a.2.map q.dictionary).getD .privateKey

abbrev DatumColumns (P : TensorTy) (s : RowShift.Layout n) :=
  ∀ K, NativeVar s K → KeyColumn → Values P R0

private def bounds (columns : DatumColumns P s) (q : KeyTable P s keys) (a : Address keys) (col : KeyColumn) : Values P R0 :=
  if (pressureCode (keyAt q a)).isSome then (keyAt q a).columnMap columns col
  else zeroScalar

private def coeffAt (b : BasisSources q) (a : Address keys) : Values P (Vec (b.degree+1)) :=
  match a.2 with
  | none => zeroVector _
  | some i =>
    let d : Fin (b.degree+1) := ⟨((pressureCode (q.dictionary i)).map fun p => p.2.2).getD 0,
      Nat.lt_succ_of_le (b.fits i)⟩
    if (pressureCode (q.dictionary i)).isSome then
      (b.coefficients i).pipeMaps ((selectedRow d).pipeMaps (pad (d.val+1) (b.degree+1)))
    else zeroVector _

/-- The gauge endpoint program queries the original dictionary key indices. -/
def BasisSources.queriesUsing (columns : DatumColumns P s) (b : BasisSources q)
    (tree : Values P (ComplexNode.CVec total)) (a : Fin rows → Address keys) :
    Queries P rows (b.degree+1) keys where
  address := a
  active := active q ∘ a
  radial := radial q ∘ a
  input :=
    { coefficients := stackRows (coeffAt b ∘ a)
      low := stackScalars (fun i => bounds columns q (a i) .lower)
      high := stackScalars (fun i => bounds columns q (a i) .upper)
      radial := tree.pipeMaps (Packed.intVector (fun i => if radial q (a i) then 1 else 0)) }

private def basisArgs (columns : DatumColumns P s) (b : BasisSources q) (i : Fin keys) :
    TensorMap (P :: Tests width) (CellBasis.Args b.degree) :=
  (static (collect (.cons (b.coefficients i) (.cons (bounds columns q (0,some i) .lower)
    (.cons (bounds columns q (0,some i) .upper) .nil))))).pairMaps slack

private def liftBasis (columns : DatumColumns P s) (b : BasisSources q) (i : Fin keys)
    (r : Region (BasisCoefficients b.degree) [R0,R0,R0]) : Region P (Tests width) :=
  ⟨r.shapes,(basisArgs columns b i).pipeMaps r.residuals⟩

private def strictWidth (columns : DatumColumns P s) (i : Fin keys) : Region P (Tests width) :=
  let limits :=
    (bounds columns q (0,some i) .lower).pairMaps (bounds columns q (0,some i) .upper)
  let margin : TensorMap [R0,R0] [R0] :=
    tensorMap [lower,upper] =>
      letTensor d : R0 := ∑ᵀ over [lower,upper] => upper - lower;
      yieldTensors [d]
  ⟨[[]], static (limits.pipeMaps margin)⟩

def BasisSources.regionsUsing (columns : DatumColumns P s) (b : BasisSources q) : List (Region P (Tests width)) :=
  (List.finRange keys).flatMap fun i =>
    if (pressureCode (q.dictionary i)).isSome then
      strictWidth (q := q) columns i :: (CellBasis.checks b.degree 0).map (liftBasis columns b i)
    else []

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
