import Translation.CellCalculusRecordRows
import Translation.CellCalculusRecordPins
import Translation.TreeCandidateAppend

namespace AlpogeBuckmaster.Translation.TreeCandidate.Packed
open NumericalCertificates RealNode Breakdown.CertCell
open ComplexNode (CVec)
open CellCalculusRecord (FiniteLayout Fields project)
open Breakdown.CertCell.Bridge (CreditPatch)
noncomputable section

variable {P : TensorTy} {shift : RowShift.Layout n}

/-- The native leaf matrix reads the same cell-form slot used by the decoded
cell calculus, even if the tree enumerates the rows separately. -/
theorem cellForm_at (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (s : Layout (l.decode w D same)) (c : Codes s)
    (v : Tensor (Data s c)) (K : Fin D.mesh.count)
    (a b : SignedTree.CellRow (l.decode w D same) K) :
    let f := l.fields w D same
    let Q := l.withCharges w D same
    (leafTables s (tables s c v)).cell K (pairCoord (s.cellRow K a) (s.cellRow K b)) =
      f.cellForm (K.cast (congrArg CellMesh.count same).symm) (f.paperRow Q same K a) (f.paperRow Q same K b) :=
  ((leafTables_matches s (tables s c v)).cell K a b).trans
    ((l.fields w D same).paperRow_form (l.withCharges w D same) same K a b)

private theorem paperCreditCount (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) : (f.toPaper D same).creditCount = f.creditCount := by
  subst M
  rfl

private theorem paperCreditPatch (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) (j : Fin (f.toPaper D same).creditCount) :
    (f.toPaper D same).creditPatch j = f.creditPatch (j.cast (paperCreditCount f D same)) := by
  subst M
  rfl

def creditIndex (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (j : Fin (l.decode w D same).creditCount) : Fin l.patchCount :=
  j.cast (paperCreditCount (l.fields w D same) (l.withCharges w D same) same)

theorem creditPatch_at (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (j : Fin (l.decode w D same).creditCount) :
    (l.decode w D same).creditPatch j = (l.patch (creditIndex l w D same j)).decode w :=
  paperCreditPatch (l.fields w D same) (l.withCharges w D same) same j

private theorem credit_cast {p q : CreditPatch} (e : p = q) (a b : Fin p.dataCount) :
    p.credit a b =
      q.credit (a.cast (congrArg CreditPatch.dataCount e)) (b.cast (congrArg CreditPatch.dataCount e)) := by
  subst q
  rfl

/-- The credit leaf reads the matrix of the same physical patch checked by
the cell record's credit evaluator. -/
theorem creditForm_at (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (s : Layout (l.decode w D same)) (c : Codes s)
    (v : Tensor (Data s c)) (j : Fin (l.decode w D same).creditCount)
    (a b : Fin ((l.decode w D same).creditPatch j).dataCount) :
    let d := congrArg CreditPatch.dataCount (creditPatch_at l w D same j)
    (leafTables s (tables s c v)).credit j (pairCoord a b) =
      (l.patch (creditIndex l w D same j)).creditData w (pairCoord (a.cast d) (b.cast d)) := by
  let e := creditPatch_at l w D same j
  change ((l.decode w D same).creditPatch j).credit a b = _
  calc
    _ = ((l.patch (creditIndex l w D same j)).decode w).credit
        (a.cast (congrArg CreditPatch.dataCount e))
        (b.cast (congrArg CreditPatch.dataCount e)) := credit_cast e a b
    _ = _ := rfl

/-- The cell prefix fixes the physical fields and therefore the native row
types of the appended tree. The total payload size is fixed before decoding. -/
def recordPrefix (baseWidth extra : ℕ) (w : Tensor (AppendBlock.Data baseWidth extra)) :
    Tensor (CVec baseWidth) :=
  project (AppendBlock.prefixMap baseWidth extra) w

def recordTreeData {Q : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry Q}
    (baseWidth extra : ℕ) (w : Tensor (AppendBlock.Data baseWidth extra))
    (s : Layout R) (c : Codes s) (sameWidth : extra = width s c) : Tensor (Data s c) :=
  cast (congrArg (fun n => Tensor (CVec n)) sameWidth) (project (treeInput baseWidth extra) w)

/-- A single passing payload yields the tree conditions for the exact
cell calculus decoded from its prefix. -/
theorem recordTreeConditions (baseWidth extra : ℕ) (w : Tensor (AppendBlock.Data baseWidth extra))
    (l : FiniteLayout (CVec baseWidth) shift k) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh (recordPrefix baseWidth extra w) = D.mesh)
    (s : Layout (l.decode (recordPrefix baseWidth extra w) D same)) (c : Codes s)
    (sameWidth : extra = width s c)
    (pass : Checks s c (recordTreeData baseWidth extra w s c sameWidth)) :
    TreeConditionsGiven (l.withCharges (recordPrefix baseWidth extra w) D same)
      (l.decode (recordPrefix baseWidth extra w) D same)
      (entry s c (recordTreeData baseWidth extra w s c sameWidth)) :=
  conditions_of_checks s c _ pass

theorem cellFormWithPins_at (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (s : Layout (l.decodeWithPins w D same)) (c : Codes s)
    (v : Tensor (Data s c)) (K : Fin D.mesh.count)
    (a b : SignedTree.CellRow (l.decodeWithPins w D same) K) :
    let f := l.fields w D same
    let Q := l.withCharges w D same
    (leafTables s (tables s c v)).cell K (pairCoord (s.cellRow K a) (s.cellRow K b)) =
      f.cellForm (K.cast (congrArg CellMesh.count same).symm) (f.paperRow Q same K a) (f.paperRow Q same K b) :=
  ((leafTables_matches s (tables s c v)).cell K a b).trans
    ((l.fields w D same).paperRow_form (l.withCharges w D same) same K a b)

theorem creditPatchWithPins_at (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (j : Fin (l.decodeWithPins w D same).creditCount) :
    (l.decodeWithPins w D same).creditPatch j = (l.patch (creditIndex l w D same j)).decode w :=
  creditPatch_at l w D same j

theorem creditFormWithPins_at (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (s : Layout (l.decodeWithPins w D same)) (c : Codes s) (v : Tensor (Data s c))
    (j : Fin (l.decodeWithPins w D same).creditCount)
    (a b : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) :
    let d := congrArg CreditPatch.dataCount (creditPatchWithPins_at l w D same j)
    (leafTables s (tables s c v)).credit j (pairCoord a b) =
      (l.patch (creditIndex l w D same j)).creditData w (pairCoord (a.cast d) (b.cast d)) := by
  exact (credit_cast (creditPatchWithPins_at l w D same j) a b).trans
    ((l.patch (creditIndex l w D same j)).credit_eq w _ _)

/-- The packed tree and the closed-pin hypothesis use the same decoded cell record. -/
theorem recordTreeConditionsWithPins (baseWidth extra : ℕ) (w : Tensor (AppendBlock.Data baseWidth extra))
    (l : FiniteLayout (CVec baseWidth) shift k) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh (recordPrefix baseWidth extra w) = D.mesh)
    (s : Layout (l.decodeWithPins (recordPrefix baseWidth extra w) D same)) (c : Codes s)
    (sameWidth : extra = width s c)
    (pass : Checks s c (recordTreeData baseWidth extra w s c sameWidth)) :
    TreeConditionsGiven (l.withCharges (recordPrefix baseWidth extra w) D same)
      (l.decodeWithPins (recordPrefix baseWidth extra w) D same)
      (entry s c (recordTreeData baseWidth extra w s c sameWidth)) :=
  conditions_of_checks s c _ pass

end
end AlpogeBuckmaster.Translation.TreeCandidate.Packed
