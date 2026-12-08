import Translation.AssemblyRowFunctionalNativeBudgetWeakReplay

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Assembly CellCalculus Breakdown.CellCert.CellAnalysis
open AssemblyRows.NativeBand (modelCoefficientTerm modelCoefficientTerm_read tableCoeff)
open AssemblyRows AssemblyRows.NativeProgram AssemblyGamma.NativeCertificate
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open CellReductionCredit (ScalarMap scalarAt constant_eval)
open private constantCheck from Translation.AssemblyRowFunctionalNativeBudgetProgram
open private partners groupHarmonics
  from Translation.AssemblyRowFunctionalNativeBudgetSchedule
open private modelDegree_bound from Translation.AssemblyRowFunctionalNativeBandDegree
open private budgetCell_mem from Translation.AssemblyRowFunctionalNativeBudgetWeakReplay
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 2600000

private theorem harmonicMargin_pos {D : CellLayerData k C e' m'}
    {R : CellCalculusEntry D} (blocks : AssemblyEntry D R) (coupling : CouplingEntries D R)
    (operands : RowBudgetOperands P D.mesh.count) (x : Tensor P) (K : Fin D.mesh.count)
    (ι : D.mesh.tested K) (α : modelLabels D K)
    (covered : ι.val - α.val ∈ D.mesh.resolved K ∨ ι.val - α.val ∈ D.mesh.band K ∨
      ∃ g, ι.val - α.val ∈ (coupling.potential K).rowPartners g ∧ α.val ∈ (coupling.potential K).groupHarmonics g) :
    0 < scalarAt (strictBudgetMap blocks coupling operands ⟨K, .harmonic, (ι, α)⟩) x := by
  classical
  norm_num [strictBudgetMap, constantCheck, covered, constant_eval]

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "l" => a.cells.forReduction s a.reduction
local notation "shift" => (rowLayout s).rowShift
local notation "model" => rowModelInput s a
local notation "degree" => staticCrossDegree s

variable (w : (staticRowBudgetCertificate l v.assembly s.model model rowPiMap degree).witness)
local notation "B" => entries s a v.shells v.offset w.val
local notation "D₀" => replayData s a w.val v.reps B
local notation "same" => cellMesh s a w.val v.reps B
local notation "L" => v.cellPlan.axes l w.val D₀ same
local notation "D₁" => (l).withCharges w.val D₀ same
local notation "R₁" => (l).decodeWithPins w.val D₀ same
local notation "Q" => AssemblyCouplingPacked.decode (D := D₁) (R := R₁) («L» := L)
  (v.assembly.couplingLayout l w.val D₀ same) w.val

local notation "ops" => staticRowBudgetOperands l v.assembly s.model model rowPiMap
local notation "A" => decodeAssembly (D := D₁) (R := R₁) L
  (v.assembly.blockTables l w.val D₀ same) (cellActuatorModel D₁)

private theorem rowHarmonicCover_of_schedule (mesh : IsCellMesh (D₁).mesh)
    (K : Fin n) (ι : (D₁).mesh.tested K) (α : modelLabels (D₁) K) :
    ι.val - α.val ∈ (D₁).mesh.resolved K ∨ ι.val - α.val ∈ (D₁).mesh.band K ∨
      ∃ g, ι.val - α.val ∈ ((Q).potential K).rowPartners g ∧ α.val ∈ ((Q).potential K).groupHarmonics g := by
  classical
  by_contra hn
  let fields := [InstanceModel.Field.velocity, .vorticity, .strain, .vorticityGrad]
  let labels := fields.foldr (fun f out => InstanceModel.labels s.model K f ∪ out) ∅
  obtain ⟨ha, p, hp, nonzero⟩ := Finset.mem_filter.mp α.2
  change α.val ∈ InstanceModel.labels s.model K .velocity ∪
    InstanceModel.labels s.model K .vorticity ∪ InstanceModel.labels s.model K .strain ∪
      InstanceModel.labels s.model K .vorticityGrad at ha
  have hlabels : α.val ∈ labels := by
    simpa only [labels, fields, List.foldr_cons, List.foldr_nil, Finset.union_empty,
      Finset.mem_union, or_assoc] using ha
  have hz : 0 ≤ p.2 := (mesh.box_valid K).z_order.1.trans hp.2.1
  have vanished (f : InstanceModel.Field) (hf : f ∈ fields) (j : ℕ) (hj : j < f.components) :
      (InstanceModel.polynomial s.model (TreeCandidate.Program.read model w.val)
        K f α.val j).eval ((D₁).mesh.box K) p = 0 := by
    let coeff := modelCoefficientTerm s.model model K f α.val j (degree K)
    have mem : vanish (width := 0) coeff ∈ staticRowHarmonicCover l v.assembly s.model model degree K := by
      unfold staticRowHarmonicCover
      apply List.mem_flatMap.mpr
      refine ⟨ι.val, Finset.mem_toList.mpr ι.2, ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨α.val, Finset.mem_toList.mpr hlabels, ?_⟩
      rw [ite_eq_right (show ¬ (ι.val - α.val ∈ ((shift).mesh.cells K).resolved ∨
        ι.val - α.val ∈ ((shift).mesh.cells K).band ∨
        ∃ g, ι.val - α.val ∈ partners l v.assembly K g ∧
          α.val ∈ groupHarmonics l v.assembly K g) from hn)]
      exact List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩
    have pass := vanish_sound coeff w.val (tested_of_witness _ w
      (budgetCell_mem s a v K _ (by simp only [List.mem_append]; exact Or.inr mem)))
    have hd : (InstanceModel.polynomial s.model (TreeCandidate.Program.read model w.val)
        K f α.val j).deg ≤ degree K :=
      (modelDegree_bound _ _ _ _ _ _).trans (le_max_left ..)
    rw [← crossPad_eval _ _ _ hd, ← modelCoefficientTerm_read s.model model w.val K f α.val j (degree K) hd]
    have zero : tableCoeff (TreeCandidate.Program.read coeff w.val) = 0 := by
      funext i j
      exact pass.at i j
    rw [show modelCoefficientTerm s.model model K f α.val j (degree K) = coeff from rfl, zero]
    simp [AssemblyElimination.eval]
  have evalZero (f : InstanceModel.Field) (hf : f ∈ fields) (j : ℕ) (hj : j < f.components) :
      (InstanceModel.polynomial s.model (Reduction.polynomialData s (a.data w.val))
        K f α.val j).eval ((D₁).mesh.box K) p = 0 := by
    exact rowModelInput_at s a w.val ▸ vanished f hf j hj
  rcases nonzero with (⟨j,hj⟩ | ⟨j,hj⟩ | ⟨i,j,hj⟩ | ⟨i,j,hj⟩)
  · apply hj
    simp only [CellVecField.planeValue, labelValueAt, ite_eq_left hz]
    exact evalZero .velocity (by simp [fields]) j.val j.isLt
  · apply hj
    simp only [CellVecField.planeValue, labelValueAt, ite_eq_left hz]
    exact evalZero .vorticity (by simp [fields]) j.val j.isLt
  · apply hj
    simp only [CellMatField.planeValue, labelValueAt, ite_eq_left hz]
    exact evalZero .strain (by simp [fields]) (3*i.val+j.val) (by change 3*i.val+j.val < 9; omega)
  · apply hj
    simp only [CellMatField.planeValue, labelValueAt, ite_eq_left hz]
    exact evalZero .vorticityGrad (by simp [fields]) (3*i.val+j.val) (by change 3*i.val+j.val < 9; omega)

private theorem harmonicBudget_pos (mesh : IsCellMesh (D₁).mesh) (K : Fin n) (i : RowStrictAxis Q K .harmonic) :
    0 < scalarAt (strictBudgetMap A Q ops ⟨K, .harmonic, i⟩) w.val := by
  rcases i with ⟨ι, α⟩
  exact harmonicMargin_pos A Q ops w.val K ι α (rowHarmonicCover_of_schedule s a v w mesh K ι α)


end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
