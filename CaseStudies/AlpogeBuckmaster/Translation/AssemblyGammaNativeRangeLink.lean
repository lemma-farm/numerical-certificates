import Translation.AssemblyGammaNativeRangeInputs
import Translation.AssemblyGammaNativeRangePaper

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates RealNode TreeCandidate.Program
open ComplexNode (CMat)
open Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellCoordinates (keyOf)
open CellCalculusRecord (FiniteLayout Native NativeVar)
open TreeGaugePhysical (Queries addressKey)
open private isRow allowsImaginary from Translation.AssemblyEliminationRange
open private embeddingAddress from Translation.AssemblyGammaNativeRangeInputs
open private cellAddress from Translation.TreeGaugeDirections

noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}
variable {p : TreeCandidate.Static.Plan l} {P : TensorTy}
variable (cell : Tensor Q) (D : CellLayerData k C e m) (same : l.toLayout.mesh cell = D.mesh)

local notation "D₀" => l.withCharges cell D same
local notation "R₀" => l.decodeWithPins cell D same
local notation "atCell" => TreeRowNative.nativeCell l cell D same
local notation "datum" => TreeRowNative.datumEquiv l cell D same

private theorem portCount_eq (K : Fin D.mesh.count) : (R₀).portCount K = l.ports (atCell K) := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    rfl

private theorem resolved_eq (K : Fin D.mesh.count) :
    D.mesh.resolved K = (shift.mesh.cells (atCell K)).resolved := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    rfl

def nativePaperLabel (K : Fin D.mesh.count) :
    (D.mesh.resolved K : Type) ≃ Fin (nativeLabelCount shift (atCell K)) :=
  (Equiv.cast (congrArg (fun s : Finset (ℤ × ℤ) => ↥s) (resolved_eq cell D same K))).trans
    (Fintype.equivFin _)

private def paperNativeIndex (K : Fin D.mesh.count) : CellVars D₀ R₀ K ≃ Native shift l.ports k (atCell K) :=
  Equiv.sumCongr (Equiv.sumCongr (datum K) (Equiv.cast (congrArg Fin (portCount_eq cell D same K))))
    (Equiv.refl _)

def nativePaperRow (K : Fin D.mesh.count) : CellVars D₀ R₀ K ≃ Fin (l.rowCount (atCell K)) :=
  (paperNativeIndex cell D same K).trans (l.cellRow (atCell K))

private theorem nativePaperRow_read (K : Fin D.mesh.count) (v : CellVars D₀ R₀ K) :
    (l.cellRow (atCell K)).symm (nativePaperRow cell D same K v) =
        paperNativeIndex cell D same K v :=
  (l.cellRow (atCell K)).symm_apply_apply _

theorem nativePaperRow_datum (K : Fin D.mesh.count) (b : TreeRowNative.PaperVar l cell D same K) :
    nativePaperRow cell D same K (.inl (.inl b)) =
      l.cellRow (atCell K) (.inl (.inl (datum K b))) := rfl

theorem nativeAllowImaginary_paper (K : Fin D.mesh.count) (v : CellVars D₀ R₀ K) :
    nativeAllowImaginary l (atCell K) (nativePaperRow cell D same K v) = allowsImaginary v := by
  unfold nativeAllowImaginary
  rw [nativePaperRow_read]
  rcases v with (d | q) | q <;> rfl

variable (z : TreeRowNative.Plan p) (tree : Values P p.Data) (w : Tensor P)
variable (keys : p.KeyValues) (sources : TreeRowNative.Sources z P)

local notation "plan" => p.realize cell D same keys
local notation "codes" => p.codes cell D same keys
local notation "raw" => TreeCandidate.Packed.tables plan codes (read tree w)
local notation "T₀" => TreeCandidate.decode plan raw
local notation "W₀" => TreeRowConditions.decodeRows plan raw (z.decode cell D same sources w keys raw)

theorem nativeActive_paper (K : Fin D.mesh.count) (v : CellVars D₀ R₀ K) :
    nativeActive z (atCell K) (nativePaperRow cell D same K v) = true ↔ isRow W₀ K v := by
  unfold nativeActive
  rw [nativePaperRow_read]
  rcases v with (b | q) | q
  · exact ((z.reason (atCell K) (datum K b)).decode_active (T := T₀)
      (sources (atCell K) (datum K b)) w b (datum K).symm
      (TreeRowNative.relationEquiv l cell D same K b) keys.dictionary (Equiv.refl (Fin p.slaved))).symm
  · change false = true ↔ False
    decide
  · change false = true ↔ False
    decide

theorem nativeGaugeTable_paper (q : Queries P l.embeddingCount terms p.keys)
    (unique : Function.Injective keys.dictionary) (matchQuery : q.Matches w keys.dictionary)
    (K : Fin D.mesh.count)
    (address : ∀ v : CellVars D₀ R₀ K,
      let i := embeddingAddress l (atCell K) (nativePaperRow cell D same K v)
      (q.address i).1 = (cellAddress (R := R₀) K v).1 ∧
        addressKey keys.dictionary (q.address i) = (cellAddress (R := R₀) K v).2)
    (v : CellVars D₀ R₀ K) (j : Fin p.gaugeClasses) :
    read (nativeGaugeTable p tree q (atCell K)) w (pairCoord (nativePaperRow cell D same K v) j) =
      (T₀).gaugeDir K j v := by
  rw [nativeGaugeTable_at, q.complexDirection_at tree w p.gauge p.ends keys.dictionary unique matchQuery]
  dsimp only at address
  rw [(address v).1, (address v).2]
  rcases v with (a | a) | a <;> rfl

end
end AlpogeBuckmaster.Translation.AssemblyGamma
