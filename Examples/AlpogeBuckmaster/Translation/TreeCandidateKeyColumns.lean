import Translation.TreeCandidateKeyCode
import Translation.CellReductionCreditCover

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates RealNode Breakdown.CertCell
open CellReductionCredit (ScalarMap scalarAt constant)
open private vectorAt vectorAt_eval from Translation.CellReductionCreditCover
open private coord from Translation.TreeCandidateKeySources
open private sideField from Translation.TreeRowReasonDictionary
open CellCalculusRecord (FiniteLayout NativeVar)
noncomputable section

private def sideColumn (tag : ℤ) (mode : ℤ) (radial : Bool) (face : TensorMap [P] [Vec 3])
    (component degree : ℕ) : KeyColumn → ScalarMap P
  | .kind => constant tag
  | .mode => constant mode
  | .radial => constant (if radial then 1 else 0)
  | .level => vectorAt face 0
  | .lower => vectorAt face 1
  | .upper => vectorAt face 2
  | .component => constant component
  | .degree => constant degree

private def pointColumn (tag mode : ℤ) (point : TensorMap [P] [Vec 2]) (component : ℕ) :
    KeyColumn → ScalarMap P
  | .kind => constant tag
  | .mode => constant mode
  | .lower => vectorAt point 0
  | .level => vectorAt point 1
  | .component => constant component
  | _ => constant 0

def KeySource.columnMap {s : RowShift.Layout n}
    (cell : ∀ K, NativeVar s K → KeyColumn → ScalarMap P) : KeySource P s → KeyColumn → ScalarMap P
  | .datum K a => cell K a
  | .velocity m r v a d => sideColumn 0 m r v a.val d
  | .gradient m r v a d => sideColumn 1 m r v a.val d
  | .pressure m r v d => sideColumn 2 m r v 0 d
  | .corner m v a => pointColumn 3 m v a.val
  | .stream v => pointColumn 4 0 v 0
  | .privateKey => fun c => match c with
    | .kind => constant 5
    | _ => constant 0

variable {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)

theorem KeySource.columnMap_eval (cell : ∀ K, NativeVar s K → KeyColumn → ScalarMap P)
    (atDatum : ∀ K a (c : KeyColumn), scalarAt (cell K a c) w =
      c.read ((KeySource.datum K a).read l w D same)) (q : KeySource P s) (c : KeyColumn) :
    scalarAt (q.columnMap cell c) w = c.read (q.read l w D same) := by
  cases q with
  | datum K a => exact atDatum K a c
  | velocity _ r _ _ _ | gradient _ r _ _ _ | pressure _ r _ _ =>
    cases c <;> cases r <;> simp [columnMap,sideColumn,read,KeyColumn.read,KeyColumn.field,
      TreeRowReason.KeyField.read,sideField,coord,vectorAt_eval]
  | corner | stream | privateKey =>
    cases c <;> simp [columnMap,pointColumn,read,KeyColumn.read,KeyColumn.field,
      TreeRowReason.KeyField.read,coord,vectorAt_eval]

theorem KeySource.canonical
    (atDatum : ∀ K a, CanonicalKey ((KeySource.datum K a).read l w D same)) (q : KeySource P s) :
    CanonicalKey (q.read l w D same) := by
  cases q with
  | datum K a => exact atDatum K a
  | velocity | gradient | pressure => rfl
  | corner | stream | privateKey => trivial

end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
