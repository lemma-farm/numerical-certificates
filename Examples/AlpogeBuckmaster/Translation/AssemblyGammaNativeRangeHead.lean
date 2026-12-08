import Translation.AssemblyGammaNativeRangeLink

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates RealNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellCoordinates (keyOf)
open CellCalculusRecord (FiniteLayout)
open TreeGaugePhysical (Queries addressKey)
open private embeddingAddress from Translation.AssemblyGammaNativeRangeInputs
open private resolved_eq from Translation.AssemblyGammaNativeRangeLink
open private cellAddress from Translation.TreeGaugeDirections
open private face from Translation.AssemblyEliminationHead
open private layout_eq from Translation.TreeRowNative

noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}
variable {p : TreeCandidate.Static.Plan l} {P : TensorTy}
variable (cell : Tensor Q) (D : CellLayerData k C e m) (same : l.toLayout.mesh cell = D.mesh)

local notation "D₀" => l.withCharges cell D same
local notation "R₀" => l.decodeWithPins cell D same
local notation "atCell" => TreeRowNative.nativeCell l cell D same

private theorem labelCast_val {s t : Finset (ℤ × ℤ)} (h : s = t) (i : s) :
    ((Equiv.cast (congrArg (fun u : Finset (ℤ × ℤ) => (u : Type)) h)) i).val = i.val := by
  subst t
  rfl

private theorem nativePaperLabel_read (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    ((Fintype.equivFin (NativeLabels shift (atCell K))).symm (nativePaperLabel cell D same K ι)).val =
      ι.val := by
  rw [nativePaperLabel, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact labelCast_val (resolved_eq cell D same K) ι

private theorem labelLookup_eq (labels : Finset (ℤ × ℤ)) (a : ℤ × ℤ)
    (i : Fin (Fintype.card (labels : Type))) :
    (if h : a ∈ labels then some (Fintype.equivFin (labels : Type) ⟨a, h⟩) else none) = some i ↔
      a = ((Fintype.equivFin (labels : Type)).symm i).val := by
  let e := Fintype.equivFin (labels : Type)
  by_cases h : a ∈ labels
  · simp only [dite_eq_left h, Option.some.injEq]
    constructor
    · intro eq
      have eq' := congrArg e.symm eq
      rw [Equiv.symm_apply_apply] at eq'
      exact congrArg Subtype.val eq'
    · intro eq
      have eq' : (⟨a, h⟩ : labels) = e.symm i := Subtype.ext eq
      rw [eq', Equiv.apply_symm_apply]
  · have hn : a ≠ (e.symm i).val := fun eq => h (eq.symm ▸ (e.symm i).property)
    simp [h, hn, e]

private theorem nativeHeadLabel_read (q : Queries P l.embeddingCount terms p.keys)
    (K : Fin D.mesh.count) (v : CellVars D₀ R₀ K) (ι : D.mesh.resolved K) :
    let i := nativePaperRow cell D same K v
    let r := embeddingAddress l (atCell K) i
    nativeHeadLabel l q (atCell K) i = some (nativePaperLabel cell D same K ι) ↔
      q.active r = true ∧ (q.address r).1 = ι.val := by
  intro i r
  change (if q.active r then
    if h : (q.address r).1 ∈ NativeLabels shift (atCell K) then
      some (Fintype.equivFin _ ⟨(q.address r).1, h⟩) else none
    else none) = some (nativePaperLabel cell D same K ι) ↔ _
  by_cases h : q.active r = true
  · rw [ite_eq_left h, labelLookup_eq, nativePaperLabel_read]
    simp [h]
  · simp [h]

variable (w : Tensor P) (keys : p.KeyValues)

set_option maxHeartbeats 1500000 in
theorem nativeHeadTable_paper (q : Queries P l.embeddingCount terms p.keys)
    (matchQuery : q.Matches w keys.dictionary)
    (K : Fin D.mesh.count)
    (address : ∀ v : CellVars D₀ R₀ K,
      let i := embeddingAddress l (atCell K) (nativePaperRow cell D same K v)
      (q.address i).1 = (cellAddress (R := R₀) K v).1 ∧
      addressKey keys.dictionary (q.address i) = (cellAddress (R := R₀) K v).2)
    (v : CellVars D₀ R₀ K) (ι : D.mesh.resolved K) :
    read (nativeHeadTable l q (atCell K)) w
      (pairCoord (nativePaperRow cell D same K v) (nativePaperLabel cell D same K ι)) =
      AssemblyElimination.finiteHeadUnit (R := R₀) K ι.1 v := by
  classical
  let r := embeddingAddress l (atCell K) (nativePaperRow cell D same K v)
  have label := nativeHeadLabel_read cell D same q K v ι
  dsimp only at label address
  rw [matchQuery.active r, (address v).2, (address v).1] at label
  rw [nativeHeadTable_at, nativeHeadVector_at, q.input.unit_at w _ matchQuery.faces r, (address v).2]
  simp only [beq_iff_eq]
  rw [if_congr label rfl rfl]
  rcases v with (⟨j,b⟩ | port) | pin
  · rcases b with x | x | x | x | ⟨n,s,d⟩ | x | x | x
    all_goals try solve
      | simp [cellAddress, TreeGauge.rowKey, keyOf, TreeGauge.pressureZero,
          AssemblyElimination.finiteHeadUnit, AssemblyElimination.finitePresUnitMoment]
    have order : (((R₀).layouts K).layout j.val).order = ProfileKey.azimuthOrder :=
      congrArg (fun o => o.order) (layout_eq l cell D same K j.val)
    have order_ne : (((R₀).layouts K).layout j.val).order ≠ 0 := by rw [order]; decide
    have mul_zero_iff : (n : ℤ) * (((R₀).layouts K).layout j.val).order = 0 ↔ (n : ℤ) = 0 := by
      simp [mul_eq_zero, order_ne]
    simp only [cellAddress, TreeGauge.rowKey, keyOf, TreeGauge.pressureZero,
      AssemblyElimination.finiteHeadUnit, AssemblyElimination.finitePresUnitMoment, mul_zero_iff,
      TreeGauge.PressureFace.ofKey, face]
    by_cases hj : j.val = ι.val <;> by_cases hn : (n : ℤ) = 0 <;> simp [hj, hn]
  · rfl
  · rfl

end
end AlpogeBuckmaster.Translation.AssemblyGamma
