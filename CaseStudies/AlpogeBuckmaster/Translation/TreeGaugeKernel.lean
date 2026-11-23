import Auxiliary.TreeGaugeKernel
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.TreeGauge
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Matrix
open Breakdown.CellCert.CellCoordinates

noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

abbrev CellRow (R : CellCalculus.CellCalculusEntry D) (K : Fin D.mesh.count) :=
  CellCalculus.CellIndex D.mesh K (R.layouts K) (R.portCount K) k

abbrev CellVariable (R : CellCalculus.CellCalculusEntry D) (K : Fin D.mesh.count) :=
  CellCalculus.CellVar D.mesh K (R.layouts K)

structure KernelLayout (T : TreeEntry D R) (rows variableRows : Fin D.mesh.count → Nat) (slaved : Nat) where
  cellRow : ∀ K, CellRow R K ≃ Fin (rows K)
  variableRow : ∀ K, CellVariable R K ≃ Fin (variableRows K)
  slavedRow : T.Slaved ≃ Fin slaved

structure KernelTables (T : TreeEntry D R) (rows variableRows : Fin D.mesh.count → Nat) (slaved : Nat) where
  cell : ∀ K, Tensor (CMat (rows K) (rows K))
  direction : ∀ K, Tensor (CMat (rows K) T.gauge.count)
  rowVec : ∀ K, Tensor (CMat (variableRows K) slaved)
  skeletonDirection : Tensor (CMat slaved T.gauge.count)
  deleted : ∀ K, Tensor (Flags (variableRows K))

variable {T : TreeEntry D R} {rows variableRows : Fin D.mesh.count → Nat} {slaved : Nat}

/-- Identify the finite inputs with the paper entries, including the deleted-key mask. -/
structure KernelTables.Matches (d : KernelTables T rows variableRows slaved)
    (e : KernelLayout T rows variableRows slaved)
    (rowVec : ∀ K, CellVariable R K → T.Slaved → ℂ) : Prop where
  cell : ∀ K a b, d.cell K (pairCoord (e.cellRow K a) (e.cellRow K b)) = R.cellForm K a b
  direction : ∀ K a c, d.direction K (pairCoord (e.cellRow K a) c) = T.gaugeDir K c a
  rowVec : ∀ K a b, d.rowVec K (pairCoord (e.variableRow K a) (e.slavedRow b)) = rowVec K a b
  skeletonDirection : ∀ a ι key c, T.evalCell a = none → T.evalKappa a = none →
    T.skelKey a = some (ι, key) →
    d.skeletonDirection (pairCoord (e.slavedRow a) c) = T.gauge.dir c ι key
  deleted : ∀ K a, d.deleted K (vecCoord (e.variableRow K a)) = 0 ↔
    ¬ T.gauge.DeletedOmitted a.1.1 (keyOf ((R.layouts K).layout a.1.1) a.2)

private def KernelTables.variableDirection (d : KernelTables T rows variableRows slaved)
    (e : KernelLayout T rows variableRows slaved) (K : Fin D.mesh.count) :
    Tensor (CMat (variableRows K) T.gauge.count) :=
  fun o => d.direction K (pairCoord
    (e.cellRow K (.inl (.inl ((e.variableRow K).symm (o 0))))) (o 1))

private def KernelTables.creditDirection (d : KernelTables T rows variableRows slaved)
    (e : KernelLayout T rows variableRows slaved) (j : Fin R.creditCount) :
    Tensor (CMat (R.creditPatch j).dataCount T.gauge.count) :=
  fun o => d.direction (R.creditOwner j (o 0)) (pairCoord
    (e.cellRow (R.creditOwner j (o 0)) (.inl (.inl (R.creditCoord j (o 0))))) (o 1))

private def KernelTables.varDirection (d : KernelTables T rows variableRows slaved)
    (e : KernelLayout T rows variableRows slaved) : Tensor (CMat slaved T.gauge.count) :=
  fun o =>
    let a := e.slavedRow.symm (o 0)
    match T.evalCell a, T.evalKappa a with
    | some ⟨K, v⟩, _ => d.direction K (pairCoord (e.cellRow K (.inl (.inl v))) (o 1))
    | none, some _ => 0
    | none, none => match T.skelKey a with
      | some _ => d.skeletonDirection o
      | none => 0

private def imagFlags (e : KernelLayout T rows variableRows slaved) : Tensor (Flags slaved) :=
  fun o => if T.evalImag (e.slavedRow.symm (o 0)) then 1 else 0

private def KernelTables.varPartDirection (d : KernelTables T rows variableRows slaved)
    (e : KernelLayout T rows variableRows slaved) : Tensor (CMat slaved T.gauge.count) :=
  partValue (imagFlags e) (d.varDirection e)
    (fun o => d.varDirection e (pairCoord (o 0) (T.gauge.conjClass (o 1))))

/-- Check both cell kernels, each credit direction and the transport of retained rows. -/
structure KernelTables.Passes (d : KernelTables T rows variableRows slaved)
    (e : KernelLayout T rows variableRows slaved) : Prop where
  kernel : ∀ K, EntriesVanish (productValue (d.cell K) (d.direction K))
  adjoint : ∀ K, EntriesVanish (productValue (adjointValue (d.cell K)) (d.direction K))
  credit : ∀ j, EntriesVanish (d.creditDirection e j)
  transport : ∀ K, TransportPasses (d.deleted K) (d.variableDirection e K)
    (productValue (d.rowVec K) (d.varPartDirection e))

variable {d : KernelTables T rows variableRows slaved} {e : KernelLayout T rows variableRows slaved}
variable {rowVec : ∀ K, CellVariable R K → T.Slaved → ℂ}

private theorem KernelTables.varDirection_at (h : d.Matches e rowVec) (a : T.Slaved)
    (c : Fin T.gauge.count) :
    d.varDirection e (pairCoord (e.slavedRow a) c) = T.varDir c a := by
  change (match T.evalCell (e.slavedRow.symm (e.slavedRow a)),
      T.evalKappa (e.slavedRow.symm (e.slavedRow a)) with
    | some ⟨K, v⟩, _ => d.direction K (pairCoord (e.cellRow K (.inl (.inl v))) c)
    | none, some _ => 0
    | none, none => match T.skelKey (e.slavedRow.symm (e.slavedRow a)) with
      | some _ => d.skeletonDirection (pairCoord (e.slavedRow a) c)
      | none => 0) = _
  rw [Equiv.symm_apply_apply]
  unfold TreeEntry.varDir
  cases ha : T.evalCell a with
  | some s =>
    rcases s with ⟨K, v⟩
    simpa [ha] using h.direction K (.inl (.inl v)) c
  | none =>
    cases hb : T.evalKappa a with
    | some b => simp
    | none =>
      cases hs : T.skelKey a with
      | some key =>
        rcases key with ⟨ι, key⟩
        exact h.skeletonDirection a ι key c ha hb hs
      | none => simp

private theorem KernelTables.varPartDirection_at (h : d.Matches e rowVec) (a : T.Slaved)
    (c : Fin T.gauge.count) :
    d.varPartDirection e (pairCoord (e.slavedRow a) c) = T.varPartDir c a := by
  unfold KernelTables.varPartDirection
  rw [partValue_at]
  change (if imagFlags e (vecCoord (e.slavedRow a)) = 0 then
    (d.varDirection e (pairCoord (e.slavedRow a) c) +
      d.varDirection e (pairCoord (e.slavedRow a) (T.gauge.conjClass c))) / 2
    else (d.varDirection e (pairCoord (e.slavedRow a) c) -
      d.varDirection e (pairCoord (e.slavedRow a) (T.gauge.conjClass c))) / (2 * Complex.I)) = _
  rw [KernelTables.varDirection_at h, KernelTables.varDirection_at h]
  cases hi : T.evalImag a <;> simp [imagFlags, vecCoord, TreeEntry.varPartDir, hi]

theorem KernelTables.kernel (h : d.Matches e rowVec) (p : d.Passes e) :
    ∀ K c, R.cellForm K *ᵥ T.gaugeDir K c = 0 ∧ (R.cellForm K)ᴴ *ᵥ T.gaugeDir K c = 0 := by
  intro K c
  constructor
  · funext a
    have ha := (p.kernel K).at (e.cellRow K a) c
    rw [productValue_at, ← (e.cellRow K).sum_comp] at ha
    simpa only [Function.comp_apply, h.cell, h.direction, Matrix.mulVec, dotProduct, Pi.zero_apply] using ha
  · funext a
    have ha := (p.adjoint K).at (e.cellRow K a) c
    rw [productValue_at, ← (e.cellRow K).sum_comp] at ha
    simpa only [Function.comp_apply, adjointValue_at, h.cell, h.direction, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Pi.zero_apply] using ha

theorem KernelTables.credit (h : d.Matches e rowVec) (p : d.Passes e) :
    ∀ j a c, T.gaugeDir (R.creditOwner j a) c (.inl (.inl (R.creditCoord j a))) = 0 := by
  intro j a c
  have ha := (p.credit j).at a c
  change d.direction (R.creditOwner j a)
    (pairCoord (e.cellRow (R.creditOwner j a) (.inl (.inl (R.creditCoord j a)))) c) = 0 at ha
  rwa [h.direction] at ha

theorem KernelTables.transport (h : d.Matches e rowVec) (p : d.Passes e) :
    T.GaugeRowTransport rowVec := by
  let _ : Fintype T.Slaved := T.slavedFintype
  intro K a c ha
  have he := TransportPasses.at _ _ _ (p.transport K) (e.variableRow K a) c ((h.deleted K a).mpr ha)
  rw [productValue_at, ← e.slavedRow.sum_comp] at he
  have hdir : d.variableDirection e K (pairCoord (e.variableRow K a) c) =
      T.gaugeDir K c (.inl (.inl a)) := by
    change d.direction K (pairCoord (e.cellRow K (.inl (.inl ((e.variableRow K).symm
      (e.variableRow K a))))) c) = _
    rw [Equiv.symm_apply_apply, h.direction]
  simpa only [Function.comp_apply, hdir, h.rowVec, KernelTables.varPartDirection_at h] using he

end
end AlpogeBuckmaster.Translation.TreeGauge
