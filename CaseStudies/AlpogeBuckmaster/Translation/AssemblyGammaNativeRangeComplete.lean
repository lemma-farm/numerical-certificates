import Translation.AssemblyGammaNativeRangeHead
import Translation.AssemblyGammaNativeRangeRowAlignment
import Translation.TreeRowNativeAddress

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates RealNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus
open CellCalculusRecord (FiniteLayout)
open TreeGaugePhysical (Queries addressKey)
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

variable (z : TreeRowNative.Plan p) (tree : Values P p.Data) (w : Tensor P)
variable (keys : p.KeyValues) (sources : TreeRowNative.Sources z P)

local notation "plan" => p.realize cell D same keys
local notation "codes" => p.codes cell D same keys
local notation "raw" => TreeCandidate.Packed.tables plan codes (read tree w)
local notation "T₀" => TreeCandidate.decode plan raw
local notation "W₀" => TreeRowConditions.decodeRows plan raw (z.decode cell D same sources w keys raw)

set_option maxHeartbeats 900000 in
theorem nativeSlavedTable_paper (K : Fin D.mesh.count) (b : TreeRowNative.PaperVar l cell D same K)
    (j : Fin p.slaved) :
    read (nativeSlavedTable p tree (atCell K)) w
        (pairCoord (nativePaperRow cell D same K (.inl (.inl b))) j) = (W₀).rowVec K b j := by
  rw [nativeSlavedTable_at, read_pipeMaps, nativePaperRow_datum, embeddingAddress, Equiv.symm_apply_apply]
  have addr : (plan).embeddingRow ⟨K,.inl (.inl b)⟩ =
      l.embeddingRow ⟨atCell K,.inl (.inl (datum K b))⟩ := by
    exact TreeRowNative.datum_embedding l cell D same K b
  have member : j ∈ (W₀).rowVars K b := Finset.mem_univ j
  calc
    _ = (W₀).rowCoef K b j := by
      exact congrArg (fun i =>
        read (TreeCandidate.Packed.complexMatrix (rows := l.embeddingCount) (cols := p.width)
          (TreeCandidate.Packed.fieldOffset 0 p.compiler.sharedFields 0)) (read tree w)
          (pairCoord i (finSumFinEquiv (.inl j)))) addr.symm
    _ = (W₀).rowVec K b j := (ite_eq_left member).symm

set_option maxHeartbeats 900000 in
/-- The signed-tree payload, native row reasons and checked pressure queries
determine the paper's range matrix on the fixed finite coordinate axis. -/
theorem nativeRangeOn_paper (q : Queries P l.embeddingCount terms p.keys)
    (unique : Function.Injective keys.dictionary) (matchQuery : q.Matches w keys.dictionary)
    (K : Fin D.mesh.count)
    (address : ∀ v : CellVars D₀ R₀ K,
      let i := embeddingAddress l (atCell K) (nativePaperRow cell D same K v)
      (q.address i).1 = (cellAddress (R := R₀) K v).1 ∧
        addressKey keys.dictionary (q.address i) = (cellAddress (R := R₀) K v).2)
    (v : CellVars D₀ R₀ K) (c : AssemblyElimination.RangeColumn T₀ K) :
    read (nativeRangeOn z tree q (atCell K)) w (pairCoord (nativePaperRow cell D same K v)
      (rangeColumnEquiv (paperRangeColumnEquiv (D := D₀) (R := R₀) (T := T₀) (K := K)
        (Equiv.refl _) (Equiv.refl _)
        (nativePaperLabel cell D same K) (nativePaperRow cell D same K) c))) =
      AssemblyElimination.rowRangeMatrixWithHead W₀ K
        (AssemblyElimination.finiteHeadUnit (D := D₀) (R := R₀) K) v c := by
  have hs := nativeSlavedTable_paper cell D same z tree w keys sources K
  have hg := nativeGaugeTable_paper cell D same tree w keys q unique matchQuery K address
  have hh := nativeHeadTable_paper cell D same w keys q matchQuery K address
  refine nativeRangeMap_paper W₀ K (AssemblyElimination.finiteHeadUnit (D := D₀) (R := R₀) K)
    (Equiv.refl _) (Equiv.refl _)
    (nativePaperLabel cell D same K) (nativePaperRow cell D same K)
    (nativeSlavedTable p tree (atCell K)) (nativeGaugeTable p tree q (atCell K)) (nativeHeadVector l q (atCell K))
    (nativeActive z (atCell K)) (nativeAllowImaginary l (atCell K)) (nativeHeadLabel l q (atCell K)) w
    (nativeActive_paper cell D same z tree w keys sources K)
    (nativeAllowImaginary_paper cell D same K) hs hg ?_ v c
  intro v ι
  exact (nativeHeadTable_at l q w (atCell K) (nativePaperRow cell D same K v)
    (nativePaperLabel cell D same K ι)).symm.trans (hh v ι)

end
end AlpogeBuckmaster.Translation.AssemblyGamma
