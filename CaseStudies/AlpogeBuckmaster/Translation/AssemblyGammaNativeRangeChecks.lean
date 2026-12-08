import Translation.AssemblyGammaNativeRangePlan
import Translation.AssemblyGammaNativeRangeComplete
import Translation.AssemblyEntryChecksNativeDirections
import Translation.AssemblyGammaNativeKept

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates Breakdown.CertCell Assembly CellCalculus TreeCandidate.Program
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open Breakdown.CellCert.CellAnalysis (IsCellBox)
open ComplexNode (CMat)
open CellCalculusRecord.FiniteLayout (basisDegree)
open private matrixEntries from Translation.AssemblyGammaNativeResiduals
open private pair_eta from Translation.TreeCandidate
open TreeGaugePhysical
open CellCalculusRecord (FiniteLayout)
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.FiniteLayout.withCharges

private theorem rangeMatrix_read {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    {T : TreeEntry D R} {W : RowEntry D R T}
    (S : EntryRange W P) (w : Tensor P) (pass : S.Matches w) (K : Fin D.mesh.count) :
    read (S.matrix K) w =
      matrixEntries ((rowColumns W S.columns K).submatrix (S.rows K).symm id) := by
  funext o
  let e := S.rows K
  let f := S.columns K
  let i : Fin (S.rowCount K) := o 0
  let j : Fin (S.width K) := o 1
  have index : pairCoord (e (e.symm i)) (f (f.symm j)) = o :=
    (congrArg₂ pairCoord (e.apply_symm_apply i) (f.apply_symm_apply j)).trans (pair_eta o)
  exact (congrArg (read (S.matrix K) w) index.symm).trans (pass K (e.symm i) (f.symm j))

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
    (p : TreeCandidate.Static.Plan l) (tree : Values P p.Data) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (keys : p.KeyValues) (z : TreeRowNative.Plan p) (sources : TreeRowNative.Sources z P)
    (q : Queries P l.embeddingCount terms p.keys)

set_option maxHeartbeats 1200000 in
/-- The checked dictionary queries identify the finite range with the row
matrix for the same tree plan. -/
theorem nativeRangeFromPlan_matches
    (unique : Function.Injective keys.dictionary) (matchesQueries : q.Matches w keys.dictionary)
    (address : ∀ K, AssemblyEntryChecksNative.DirectionAddresses l w D same p q keys K) :
    (nativeRangeFromPlan p tree w D same keys z sources q).Matches w := by
  intro K x j
  exact nativeRangeOn_paper w D same z tree w keys sources q unique matchesQueries K (address K) x j

section

variable {cp : CellPlan n} (a : cp.Inputs P l.rowCount k)
  (K : Fin D.mesh.count)

local notation "Q" => l.withCharges w D same
local notation "R₀" => l.decodeWithPins w D same
local notation "S" => nativeRangeFromPlan p tree w D same keys z sources q
local notation "cols" => nativeRangeColumns p tree w D same keys
local notation "J" => TreeRowNative.nativeCell l w D same K
local notation "A" => decodeAssembly (cp.axes l w D same) (a.blockTables l w D same) (AssemblyRows.cellActuatorModel Q)
local notation "G" => (AssemblyCouplingPacked.decode (a.couplingLayout l w D same) w).pairing

set_option maxHeartbeats 1150000 in
/-- Read the tested kept restriction using the finite columns of the same row plan. -/
theorem nativeRangeKept_read (matching : (S).Matches w) (valid : IsCellBox (D.mesh.box K))
    (radial height : ∀ i : Fin n, Values P (EnergyLeaf.BasisCoefficients (basisDegree shift i)))
    (energy : (l.energyTables radial height w D same K).Matches R₀) :
    read (((S).matrix K).pairMaps (nativeKeptRemainder l a J (radial J) (height J)) |>.pipeMaps
      (keptRestriction (l.rowCount J) ((S).width K))) w =
      keptTable (D := Q) (R := R₀) (l.profiles w Q same) K A (G K)
        (rowColumns (TreeRowConditions.decodeRows (p.realize w D same keys)
          (TreeCandidate.Packed.tables (p.realize w D same keys) (p.codes w D same keys) (read tree w))
          (z.decode w D same sources w keys
            (TreeCandidate.Packed.tables (p.realize w D same keys) (p.codes w D same keys) (read tree w)))) cols K) := by
  have link := rangeMatrix_read S w matching K
  simp only [nativeRangeFromPlan] at link
  rw [nativePaperRow_eq (l := l) w D same K] at link
  exact nativeKeptRestriction_read l w D same K a valid (radial J) (height J) energy.basis _ _ link

end

end
end AlpogeBuckmaster.Translation.AssemblyGamma
