import Translation.AssemblyEntryChecksNativeStaticCells
import Translation.AssemblyEntryChecksNativeCalculated
import Translation.AssemblyEntryChecksNativePressureAddresses

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyRows
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyGamma TreeGaugePhysical AssemblyBlindness
open CellCalculusRecord (FiniteLayout)
open private pressureMatrixMap pressureSourceMap from Translation.AssemblyEntryChecksNativeStaticCells
noncomputable section

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (p : CellPlan n) (v : p.Inputs P l.rowCount k) (t : TreeCandidate.Static.Plan l)
    (tree : Values P t.Data) (q : TreeGaugePhysical.Queries P l.embeddingCount terms t.keys)
    (row : Values P (RowFamily.Data shift.rows)) (rank : Fin n → ℕ)
    (factorInput : Values P (CVec (∑ K, rank K * p.rows K)))

/-- Fixed certificate on the parent tensor, independent of its numerical values. -/
def staticCertificate : Certificate P Queries :=
  certificate (staticCells l p v t tree q row rank factorInput)

variable (w : Tensor P) (D : CellLayerData k (Fin c) e m) (same : l.toLayout.mesh w = D.mesh)
    (keys : t.KeyValues)
local notation "L" => p.axes l w D same
local notation "W" => v.blockTables l w D same
local notation "idx" => TreeRowNative.nativeCell l w D same
local notation "plan" => t.realize w D same keys
local notation "codes" => t.codes w D same keys
local notation "Tree₀" => TreeCandidate.Packed.entry plan codes (CellCalculusRecord.project tree w)
local notation "Q" => l.withCharges w D same
local notation "R" => l.decodeWithPins w D same

def nativeFactorInput : Values P (CVec (weightFactorWidth L (rank ∘ idx))) :=
  (nativeWeightFactorWidth_eq l w D same p rank).symm ▸ factorInput

def NativeTestCounts : Prop :=
  ∀ K ι, D.rows.testCount K ι =
    (((RowFamily.findBlock shift.rows (idx K) ι).map fun i => (RowFamily.block shift.rows i).tests).getD 0)

def alignedCell (counts : NativeTestCounts l w D same) (K : Fin D.mesh.count) :
    CellMaps P (cellShape (T := Tree₀) L (rank ∘ idx) K) :=
  (nativeShape_eq l w D same Tree₀ p rank K (counts K)) ▸ staticCells l p v t tree q row rank factorInput (idx K)

set_option maxHeartbeats 1000000 in
theorem alignedCell_passes (counts : NativeTestCounts l w D same)
    (pass : AssemblyCellBlocks.Passes (staticCertificate l p v t tree q row rank factorInput) w)
    (K : Fin D.mesh.count) :
    (alignedCell l p v t tree q row rank factorInput w D same keys counts K).Passes w := by
  have transport {a b : CellShape} (h : a = b) (u : CellMaps P a) (pass : u.Passes w) :
      (h ▸ u).Passes w := by cases h; exact pass
  exact transport (nativeShape_eq l w D same Tree₀ p rank K (counts K)) _
    (of_witness (staticCells l p v t tree q row rank factorInput) ⟨w,pass⟩ (idx K))

section
attribute [local irreducible] CellCalculusRecord.Layout.rowData TensorMap.pipeMaps TensorMap.pairMaps

private theorem cellMaps_heq {a b : CellShape} (shape : a = b)
    (u : CellMaps P a) (v : CellMaps P b)
    (owners : HEq u.owners v.owners) (expected : HEq u.expected v.expected)
    (leak : HEq u.leak v.leak) (strain : HEq u.strain v.strain)
    (velocity : HEq u.velocity v.velocity) (kappa : HEq u.kappa v.kappa)
    (remainder : HEq u.remainder v.remainder) (weights : HEq u.weights v.weights)
    (tail : HEq u.tail v.tail) (rowMap : HEq u.rowMap v.rowMap)
    (gauge : HEq u.gauge v.gauge) (head : HEq u.head v.head)
    (pressureMatrix : HEq u.pressureMatrix v.pressureMatrix)
    (pressureSource : HEq u.pressureSource v.pressureSource) : HEq u v := by
  cases shape
  cases u
  cases v
  simp_all

private theorem pressureViews_heq {a b rows : ℕ} {F : ℕ → Type}
    (build : (size : ℕ) → (Fin size → Fin rows) → F size) (width : a = b)
    (paper : Fin a → Fin rows) (native : Fin b → Fin rows)
    (address : ∀ i, paper i = native (i.cast width)) :
    HEq (build b native) (build a paper) := by
  subst b
  have eq : paper = native := funext fun i => by simpa only [Fin.cast_refl, id_eq] using address i
  subst paper
  rfl

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2200000 in
theorem alignedCell_eq (s : PackedSeeds P L Tree₀)
    (coupling : s.coupling = v.couplingLayout l w D same) (counts : NativeTestCounts l w D same)
    (order : D.azimuthOrder = shift.rows.azimuthOrder) (K : Fin D.mesh.count) :
    alignedCell l p v t tree q row rank factorInput w D same keys counts K =
      calculatedCells l w D same v t tree q keys row s (rank ∘ idx)
        (nativeFactorInput l p rank factorInput w D same) K := by
  have shape := nativeShape_eq l w D same Tree₀ p rank K (counts K)
  have align := @eqRec_heq CellShape (CellMaps P) _ _ shape
    (staticCells l p v t tree q row rank factorInput (idx K))
  apply eq_of_heq
  refine align.trans ?_
  clear align
  let paper := fun i : Fin (Fintype.card (PressureDatum Q R K)) =>
    ((L).var K) (pressureCoord Q R ((Fintype.equivFin (PressureDatum Q R K)).symm i))
  let native := nativePressureAddress l (idx K)
  have width := pressure_card l w D same K
  have address (i) : paper i = native (i.cast width) := by
    have atRow := nativePressureAddress_at l w D same K i
    rw [nativePaperRow_eq w D same K] at atRow
    exact atRow
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuth mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh w = mesh at same
    subst mesh
    rcases rows with ⟨cellOf, labelOf, realPart, testOf, testWeight, count, testField⟩
    have countEq : count = fun K ι =>
        (((RowFamily.findBlock shift.rows K ι).map fun i => (RowFamily.block shift.rows i).tests).getD 0) := by
      funext J ι
      exact counts J ι
    subst count
    change azimuth = shift.rows.azimuthOrder at order
    subst azimuth
    rcases s with ⟨closed, supplied, offModes, exterior, farField, rows⟩
    dsimp only at coupling
    subst supplied
    refine cellMaps_heq shape _ _ ?owners ?expected ?leak ?strain ?velocity ?kappa
      ?remainder ?weights ?tail ?rowMap ?gauge ?head ?pressureMatrix ?pressureSource
    all_goals dsimp only [staticCells, calculatedCells, cellViews, calculated, nativeFactorInput,
      TreeRowNative.nativeCell]
    case pressureMatrix =>
      exact pressureViews_heq (F := fun size => Fin 6 → Values P (CMat size (l.rowCount K)))
        (fun _ => pressureMatrixMap l p v K) width paper native address
    case pressureSource =>
      exact pressureViews_heq
        (F := fun size => Fin 3 → Fin (Fintype.card (p.modes K)) → Fin 12 →
          Fin (p.degree K + 1) → Values P (CMat size (p.degree K + 1)))
        (fun _ => pressureSourceMap l p v K) width paper native address
    all_goals rfl

end

set_option maxHeartbeats 1000000 in
theorem entryChecks_of_static (s : PackedSeeds P L Tree₀)
    (coupling : s.coupling = v.couplingLayout l w D same) (counts : NativeTestCounts l w D same)
    (order : D.azimuthOrder = shift.rows.azimuthOrder)
    (u : (RowShift.certificate shift).witness) (hs : u.val = l.toLayout.rowData w)
    (source : (RowFamily.certificate shift.rows).witness)
    (rowLink : ∀ K : Fin D.mesh.count, RowSource (D := Q) shift.rows row K (idx K) w source)
    (unique : Function.Injective keys.dictionary) (faces : q.Matches w keys.dictionary)
    (address : ∀ K, DirectionAddresses l w D same t q keys K)
    (pass : AssemblyCellBlocks.Passes (staticCertificate l p v t tree q row rank factorInput) w) :
    ∃ rankAt : Fin D.mesh.count → ℕ,
      ∃ factors : WeightFactors (decodeEntries L W (s.decode w)).assembly rankAt,
        EntryChecks L W (s.decode w) factors := by
  refine ⟨rank ∘ idx,
    weightFactors L (rank ∘ idx) (nativeFactorInput l p rank factorInput w D same) w (s.decode w) W,
    ?_⟩
  apply entryChecks_of_calculated_cells l w D same v t tree q keys row s _
    (nativeFactorInput l p rank factorInput w D same) u hs source rowLink unique faces address
  intro K
  have h := alignedCell_passes l p v t tree q row rank factorInput w D same keys counts pass K
  rw [alignedCell_eq l p v t tree q row rank factorInput w D same keys s coupling counts order K] at h
  exact h

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
