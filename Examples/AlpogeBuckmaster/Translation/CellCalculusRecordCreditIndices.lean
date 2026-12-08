import Translation.TreeCandidateRecord

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates Breakdown.CertCell
open private paperCreditCount paperCreditPatch from Translation.TreeCandidateRecord
noncomputable section

variable {Q : TensorTy} {shift : RowShift.Layout n}

theorem paperCoordAt {M : CellMesh} (D : CellLayerData k C nE nM) (f : Fields k M)
    (same : M = D.mesh) (j : Fin (f.toPaper D same).creditCount)
    (r : Fin ((f.toPaper D same).creditPatch j).dataCount) :
    HEq ((f.toPaper D same).creditCoord j r)
      (f.creditCoord (j.cast (paperCreditCount f D same))
        (r.cast (congrArg Bridge.CreditPatch.dataCount (paperCreditPatch f D same j)))) := by
  subst M
  rfl

theorem fieldsCount (l : FiniteLayout Q shift k) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (h : l.toLayout.mesh w = D.mesh) :
    (l.fields w D h).creditCount = l.patchCount := by
  simp only [FiniteLayout.fields]

theorem fieldsPatch (l : FiniteLayout Q shift k) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (h : l.toLayout.mesh w = D.mesh)
    (j : Fin l.patchCount) :
    (l.fields w D h).creditPatch (j.cast (fieldsCount l w D h).symm) = (l.patch j).decode w := by
  simp only [FiniteLayout.fields]
  rfl

theorem fieldsCoordHere (l : FiniteLayout Q shift k) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (h : l.toLayout.mesh w = D.mesh)
    (j : Fin l.patchCount) (r : Fin (l.patch j).dataCount) :
    HEq ((l.fields w D h).creditCoord (j.cast (fieldsCount l w D h).symm)
        (r.cast (congrArg Bridge.CreditPatch.dataCount (fieldsPatch l w D h j)).symm))
      (cast (l.toLayout.cellVar_eq w (l.creditOwner j r)).symm (l.creditCoord j r)) := by
  simp only [FiniteLayout.fields]
  rfl

private theorem coordReindex (f : Fields k M) (a b : Fin f.creditCount) (e : a = b)
    (i : Fin (f.creditPatch a).dataCount) (j : Fin (f.creditPatch b).dataCount)
    (ij : i.cast (congrArg (fun a => (f.creditPatch a).dataCount) e) = j) :
    HEq (f.creditCoord a i) (f.creditCoord b j) := by
  subst b
  subst j
  rfl

open TreeCandidate.Packed (creditIndex creditPatchWithPins_at) in
/-- The paper coordinate addresses the raw native row of the same patch
datum, with the variable type transported to the physical owner cell. -/
theorem decodeCreditCoord (l : FiniteLayout Q shift k) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (j : Fin (l.decodeWithPins w D same).creditCount)
    (r : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) :
    let R := l.decodeWithPins w D same
    let jp := creditIndex l w D same j
    let rp := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j))
    let K := l.creditOwner jp rp
    HEq (R.creditCoord j r) (cast (l.toLayout.cellVar_eq w K).symm (l.creditCoord jp rp)) := by
  let D' := l.withCharges w D same
  let F := l.fields w D same
  let jp := creditIndex l w D same j
  let rp := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j))
  let j₀ : Fin F.creditCount := j.cast (paperCreditCount F D' same)
  let r₀ : Fin (F.creditPatch j₀).dataCount :=
    r.cast (congrArg Bridge.CreditPatch.dataCount (paperCreditPatch F D' same j))
  let j₁ : Fin F.creditCount := jp.cast (fieldsCount l w D same).symm
  let r₁ : Fin (F.creditPatch j₁).dataCount :=
    rp.cast (congrArg Bridge.CreditPatch.dataCount (fieldsPatch l w D same jp)).symm
  have hj : j₀ = j₁ := Fin.ext rfl
  have hr : r₀.cast (congrArg (fun j => (F.creditPatch j).dataCount) hj) = r₁ := Fin.ext rfl
  have left := paperCoordAt D' F same j r
  have mid := coordReindex F j₀ j₁ hj r₀ r₁ hr
  have right := fieldsCoordHere l w D same jp rp
  exact left.trans (mid.trans right)

private theorem paperOwner {M : CellMesh} (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) (j : Fin (f.toPaper D same).creditCount)
    (r : Fin ((f.toPaper D same).creditPatch j).dataCount) :
    ((f.toPaper D same).creditOwner j r).cast (congrArg CellMesh.count same).symm =
      f.creditOwner (j.cast (paperCreditCount f D same))
        (r.cast (congrArg Bridge.CreditPatch.dataCount (paperCreditPatch f D same j))) := by
  subst M
  rfl

open TreeCandidate.Packed (creditIndex creditPatchWithPins_at) in
/-- The paper patch uses the same cell owner as the native credit row. -/
theorem decodeCreditOwner (l : FiniteLayout Q shift k) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (j : Fin (l.decodeWithPins w D same).creditCount)
    (r : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) :
    let R := l.decodeWithPins w D same
    let jp := creditIndex l w D same j
    let rp := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j))
    (R.creditOwner j r).cast (congrArg CellMesh.count same).symm = l.creditOwner jp rp :=
  paperOwner (l.fields w D same) (l.withCharges w D same) same j r

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
