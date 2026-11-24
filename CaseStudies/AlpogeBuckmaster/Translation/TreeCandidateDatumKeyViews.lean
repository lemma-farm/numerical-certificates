import Translation.TreeCandidateKeyCode
import Translation.TreeCandidateProgramTools
import Translation.CellReductionCreditNativeDatum
import Translation.CellReductionCreditScalar

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates RealNode Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellAnalysis (CellBox)
open Breakdown.CellCert.CellCoordinates (SkeletonKey keyOf)
open Breakdown.CellCert.CellFormula (CellLayout)
open CellCalculusRecord (Fields FiniteLayout NativeVar PinProfile withPinProfiles)
open CellCalculusLayout (sideTag cornerTag face point intervalCoef)
open CellReductionCredit (constant faceBounds faceBounds_eval faceTuple wallTuple)
noncomputable section

variable {s : RowShift.Layout n}

private abbrev Endpoints := [R0,R0,R0,R0]

private def endpoint (walls : TensorMap [P] Endpoints) (i : Slot Endpoints R0) :
    Program.Values P R0 :=
  walls.pipeMaps (.ret (.cons i .nil))

private def sideColumn (walls : TensorMap [P] Endpoints) (tag : Fin 4)
    (kind mode : ℤ) (component degree : ℕ) : KeyColumn → Program.Values P R0
  | .kind => constant kind
  | .mode => constant mode
  | .radial => constant (if tag.val < 2 then 1 else 0)
  | .level => endpoint (walls.pipeMaps (faceBounds tag)) .here
  | .lower => endpoint (walls.pipeMaps (faceBounds tag)) (.next (.next .here))
  | .upper => endpoint (walls.pipeMaps (faceBounds tag)) (.next (.next (.next .here)))
  | .component => constant component
  | .degree => constant degree

private def pointColumn (walls : TensorMap [P] Endpoints) (p : Fin 2 × Fin 2)
    (kind mode : ℤ) (component : ℕ) : KeyColumn → Program.Values P R0
  | .kind => constant kind
  | .mode => constant mode
  | .level => endpoint walls (if p.2 = 0 then .next (.next .here) else .next (.next (.next .here)))
  | .lower => endpoint walls (if p.1 = 0 then .here else .next .here)
  | .component => constant component
  | _ => constant 0

/-- The native address fixes the metadata and any endpoint projection before the tensor is read. -/
def datumKeyColumn (l : FiniteLayout P s k) (K : Fin n) (a : NativeVar s K)
    (column : KeyColumn) : Program.Values P R0 :=
  let walls := l.toLayout.endpoints K
  let axis := (s.mesh.cells K).axis
  match a.2 with
  | .inr (.inr (.inl q)) =>
      sideColumn walls (sideTag axis q.2.1) 0 q.1 q.2.2.1.val q.2.2.2.val column
  | .inr (.inr (.inr (.inl q))) =>
      sideColumn walls (sideTag axis q.2.1) 1 q.1 q.2.2.1.val q.2.2.2.val column
  | .inr (.inr (.inr (.inr (.inl q)))) =>
      sideColumn walls (sideTag axis q.2.1) 2 q.1 0 q.2.2.val column
  | .inr (.inr (.inr (.inr (.inr (.inl q))))) =>
      pointColumn walls (cornerTag axis q.2.1) 3 q.1 q.2.2.val column
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))) =>
      pointColumn walls (cornerTag axis q) 4 0 0 column
  | _ => constant (if column = .kind then 5 else 0)

end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
