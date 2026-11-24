import Translation.AssemblyRowFunctionalNativeProjectionProgramStaticBulk
import Translation.InstanceDataReductionNativeInputs
import Translation.AssemblyEntryChecksNative

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates Breakdown.CertCell ComplexNode
open AssemblyCellBlocks.Packed AssemblyRows.ProjectionProgram
open AssemblyEntryChecksNative (Queries vanish vanish_sound)
open InstanceDataPins (Coefficients)
open TreeCandidate.Program (Values read witness_mem)
open TreeGauge (EntriesVanish)
noncomputable section
set_option hygiene false
set_option maxRecDepth 2200
set_option maxHeartbeats 800000

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "shift" => RowActuators.Layout.rowShift (rowLayout s)
local notation "l" => a.cells.forReduction s a.reduction
local notation "resolved" => fun K => ((shift).mesh.cells K).resolved

abbrev InputLayout.RowTailCross (degree : Fin n → ℕ) :=
  ∀ K, Fin (v.cellPlan.rows K) → resolved K → Fin 12 → Values P (Coefficients (degree K))

abbrev InputLayout.RowTailModes := ∀ K, resolved K ⊆ v.cellPlan.modes K

variable (views : RowProjectionViews v.cellPlan P) (covered : v.RowTailModes s a)
variable {degree : Fin n → ℕ} (cross : v.RowTailCross s a degree)

/-- The projection degree is determined by the checked, static cell metadata. -/
def rowTailDegree (K : Fin n) (ι : resolved K) (strain : Bool) : ℕ :=
  let d := (((shift).mesh.cells K).degree ι.val).2
  if strain then d else d - 1

private abbrev axisTag (K : Fin n) := ((shift).mesh.cells K).axis
private abbrev fixedMode (K : Fin n) (ι : resolved K) : v.cellPlan.modes K :=
  ⟨ι.val, covered K ι.property⟩

private def normalColumn (K : Fin n) (i : Fin (v.cellPlan.rows K)) (ι : resolved K) (j : Fin 12) :=
  normalMap (weightedSourceMap (cross K i ι j) ((l).toLayout.endpoints K) (axisTag s K))
    (views.lowMapFor K (fixedMode s a v covered K ι) i j (rowTailDegree s K ι (decide (j.val < 9))))
    ((l).toLayout.endpoints K) (axisTag s K)

private def inverseColumn (K : Fin n) (ι : resolved K) (strain : Bool) :=
  inverseMap (d := rowTailDegree s K ι strain)
    (views.inverseMapFor K (fixedMode s a v covered K ι) strain (rowTailDegree s K ι strain))
    ((l).toLayout.endpoints K) (axisTag s K)

private def bulkColumn (K : Fin n) (i : Fin (v.cellPlan.rows K)) (ι : resolved K) (j : Fin 12) :=
  bulkMap (weightedSourceMap (cross K i ι j) ((l).toLayout.endpoints K) (axisTag s K))
    (views.lowMapFor K (fixedMode s a v covered K ι) i j (rowTailDegree s K ι (decide (j.val < 9))))
    (v.cellPlan.bulkMapFor (l).rowCount v.assembly.blocks K i (fixedMode s a v covered K ι) j)
    ((l).toLayout.endpoints K)

/-- All row-tail addresses are fixed before the common parent tensor is quantified.
Each cell and resolved mode checks its two Gram inverses once. -/
def InputLayout.rowTailRegions : List (Region P Queries) :=
  (List.finRange n).flatMap fun K =>
    (resolved K).attach.toList.flatMap fun ι =>
      vanish (inverseColumn s a v views covered K ι true) ::
      vanish (inverseColumn s a v views covered K ι false) ::
      ((List.finRange (v.cellPlan.rows K)).flatMap fun i =>
        (List.finRange 12).flatMap fun j =>
          [vanish (normalColumn s a v views covered cross K i ι j),
            vanish (bulkColumn s a v views covered cross K i ι j)])

/-- Read the passed regions on the common witness at their statically enumerated addresses. -/
theorem InputLayout.rowTailPasses
    (check : (TreeCandidate.Program.certificate (v.rowTailRegions s a views covered cross)).witness)
    (K : Fin n) (i : Fin (v.cellPlan.rows K)) (ι : resolved K) (j : Fin 12) :
    EntriesVanish (read (normalColumn s a v views covered cross K i ι j) check.val) ∧
    EntriesVanish (read (inverseColumn s a v views covered K ι (decide (j.val < 9))) check.val) ∧
    EntriesVanish (read (bulkColumn s a v views covered cross K i ι j) check.val) := by
  let regions := v.rowTailRegions s a views covered cross
  have passed {rows cols : ℕ} (term : Values P (CMat rows cols)) (mem : vanish term ∈ regions) :
      EntriesVanish (read term check.val) :=
    vanish_sound term check.val fun ε hε => witness_mem regions check _ mem (fun _ : Fin 0 => 0) ε hε
  refine ⟨passed _ ?_, passed _ ?_, passed _ ?_⟩
  all_goals
    apply List.mem_flatMap.mpr ⟨K, List.mem_finRange K, ?_⟩
    apply List.mem_flatMap.mpr ⟨ι, by simp, ?_⟩
  · apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    apply List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
    apply List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
    exact List.mem_cons_self
  · cases h : decide (j.val < 9)
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
  · apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    apply List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
    apply List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
    exact List.mem_cons_of_mem _ List.mem_cons_self

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
