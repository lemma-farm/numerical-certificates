import Translation.AssemblyGammaNativeRangeLink
import Translation.AssemblyEliminationHead

namespace AlpogeBuckmaster

open NumericalCertificates Translation.RealNode Translation.TreeCandidate.Program
open Translation.ComplexNode (CMat)
open Translation.AssemblyElimination
open Breakdown.CertCell Assembly CellCalculus
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}

/-- All assembly replays use this same row and column enumeration. -/
structure EntryRange (W : RowEntry D R T) (P : TensorTy) where
  rowCount : Fin D.mesh.count → ℕ
  width : Fin D.mesh.count → ℕ
  rows : ∀ K, CellVars D R K ≃ Fin (rowCount K)
  columns : ∀ K, RangeColumn T K ≃ Fin (width K)
  matrix : ∀ K, Values P (CMat (rowCount K) (width K))

def EntryRange.Matches {W : RowEntry D R T} (S : EntryRange W P) (w : Tensor P) : Prop :=
  ∀ K a b, read (S.matrix K) w (pairCoord (S.rows K a) (S.columns K b)) =
    rowRangeMatrixWithHead W K (finiteHeadUnit K) a b

abbrev Inputs.Range (I : Inputs) (P : TensorTy) := EntryRange I.Y.rows P

end
end AlpogeBuckmaster

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates RealNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus AssemblyElimination
open ComplexNode (CMat)
open TreeGaugePhysical (Queries)
open CellCalculusRecord (FiniteLayout)
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.FiniteLayout.withCharges

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
    (p : TreeCandidate.Static.Plan l) (tree : Values P p.Data) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues)

local notation "idx" => TreeRowNative.nativeCell l w D same
local notation "plan" => p.realize w D same keys
local notation "codes" => p.codes w D same keys
local notation "raw" => TreeCandidate.Packed.tables plan codes (read tree w)
local notation "tree₀" => TreeCandidate.decode plan raw

def nativeRangeColumns (K : Fin D.mesh.count) :
    RangeColumn tree₀ K ≃ Fin (rangeWidth (l.rowCount (idx K)) p.slaved p.gaugeClasses
      (nativeLabelCount shift (idx K))) :=
  (paperRangeColumnEquiv (T := tree₀) (Equiv.refl (Fin p.slaved))
    (Equiv.refl (Fin p.gaugeClasses)) (nativePaperLabel (l := l) w D same K)
    (nativePaperRow (l := l) w D same K)).trans rangeColumnEquiv

end
end AlpogeBuckmaster.Translation.AssemblyGamma
