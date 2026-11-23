import Auxiliary.EntryChargeData
import Auxiliary.EntryChargeDataField
import Translation.EntryChargeDataPairs

namespace AlpogeBuckmaster.Translation.EntryChargeData
open NumericalCertificates RealNode Breakdown.CertCell Breakdown.CertCell.Bridge
open Breakdown.CellCert.CellAnalysis (CellBox IsCellBox)
open Breakdown.CertCell.TailBand (EntryCharges)
open MeasureTheory

/-- Row zero is shared by every label outside the finite dictionary. -/
def classRow (keys : Fin modes ↪ ℤ × ℤ) (label : ℤ × ℤ) : Fin (modes+1) :=
  match (List.finRange modes).find? (fun j => decide (keys j = label)) with
  | none => 0
  | some j => j.succ

theorem classRow_key (keys : Fin modes ↪ ℤ × ℤ) (j : Fin modes) : classRow keys (keys j) = j.succ := by
  unfold classRow
  cases h : (List.finRange modes).find? (fun i => decide (keys i = keys j)) with
  | none => exact (List.find?_eq_none.mp h j (List.mem_finRange j) (by simp)).elim
  | some i =>
    have hit := List.find?_some (p := fun k : Fin modes => decide (keys k = keys j)) h
    have eq : keys i = keys j := of_decide_eq_true hit
    exact congrArg Fin.succ (keys.injective eq)

theorem classRow_default (keys : Fin modes ↪ ℤ × ℤ) (label : ℤ × ℤ)
    (absent : ¬ ∃ j, keys j = label) : classRow keys label = 0 := by
  have missing : (List.finRange modes).find? (fun j => decide (keys j = label)) = none :=
    List.find?_eq_none.mpr fun j _ hj => absent ⟨j, of_decide_eq_true hj⟩
  simp [classRow, missing]

noncomputable section

/-- A common set of mode keys, with seven spatial fields, one stretch constant,
and one uniform bound for each physical cell. -/
structure Tables (cells modes : Nat) where
  keys : Fin modes ↪ ℤ × ℤ
  corners : Fin cells → Tensor (CornerTable (modes+1))
  stretch : Fin cells → Tensor (Vec (modes+1))
  cap : Fin cells → ℝ

private def resolvedRow (keys : Fin modes ↪ ℤ × ℤ) (labels : Finset (ℤ × ℤ)) (row : Fin (modes+1)) : Bool :=
  Fin.cases false (fun j => decide (keys j ∈ labels)) row

private theorem unresolved_row (keys : Fin modes ↪ ℤ × ℤ) (labels : Finset (ℤ × ℤ))
    (label : ℤ × ℤ) (h : label ∉ labels) : resolvedRow keys labels (classRow keys label) = false := by
  unfold classRow
  cases found : (List.finRange modes).find? (fun j => decide (keys j = label)) with
  | none => rfl
  | some j =>
    have hit := List.find?_some (p := fun k : Fin modes => decide (keys k = label)) found
    have eq : keys j = label := of_decide_eq_true hit
    simp [resolvedRow, eq, h]

def Tables.value (d : Tables cells modes) (K : Fin cells) (B : CellBox) (label : ℤ × ℤ) (field : Fin 7)
    (p : ℝ × ℝ) : ℝ :=
  fieldValue (d.corners K) (classRow d.keys label) field B.r₁ B.r₂ B.z₁ B.z₂ p

def Tables.modeCharges (d : Tables cells modes) (K : Fin cells) (B : CellBox) : ModeCharges where
  curl ι := d.value K B ι 0
  product ι := d.value K B ι 1
  gradient ι := d.value K B ι 2
  length ι := d.value K B ι 3

def Tables.entryCharges (d : Tables cells modes) (K : Fin cells) (B : CellBox) (ι : ℤ × ℤ) : EntryCharges where
  strain := (d.modeCharges K B).curl ι
  meanGrad := (d.modeCharges K B).product ι
  waveGrad := (d.modeCharges K B).gradient ι
  length := (d.modeCharges K B).length ι
  curlCharge := d.value K B ι 4
  gradCharge := d.value K B ι 5
  velCharge := d.value K B ι 6
  stretchConst := d.stretch K (vecCoord (classRow d.keys ι))

def Tables.checkArgs (d : Tables cells modes) (K : Fin cells) (row : Fin (modes+1))
    (field : Fin 7) (corner : Fin 4) (ε : ℝ) : Tuple Tensor [R0,R0,R0,R0,R0] :=
  ModeCover.scalarArgs [d.cap K, d.corners K (SignedTree.formCoord row field corner),
    d.corners K (SignedTree.formCoord row 3 corner), d.stretch K (vecCoord row), ε]

/-- Check each stored row, including the default. The geometry of a cell then
extends every corner inequality to the entire physical rectangle. -/
def Tables.Checks (d : Tables cells modes) (resolved : Fin cells → Finset (ℤ × ℤ)) : Prop :=
  ∀ K row field corner ε, 0 < ε → allPositive [[],[],[],[],[]]
    ((boundResiduals (resolvedRow d.keys (resolved K) row)).eval (d.checkArgs K row field corner ε))

def Tables.modeArgs (d : Tables cells modes) (K : Fin cells) (row : Fin (modes+1))
    (corner : Fin 4) (ε : ℝ) : Tuple Tensor [R0,R0,R0,R0,R0] :=
  ModeCover.scalarArgs [d.corners K (SignedTree.formCoord row 3 corner),
    d.corners K (SignedTree.formCoord 0 3 corner), d.corners K (SignedTree.formCoord row 1 corner),
    d.corners K (SignedTree.formCoord row 2 corner), ε]

/-- The common balancing length and the two gradient charge signs use those same corners. -/
def Tables.ModeChecks (d : Tables cells modes) : Prop :=
  ∀ K row corner ε, 0 < ε → allPositive [[],[],[]] (modeResiduals.eval (d.modeArgs K row corner ε))

private theorem mode_checked (d : Tables cells modes) (h : d.ModeChecks) (K : Fin cells)
    (row : Fin (modes+1)) (corner : Fin 4) :
    d.corners K (SignedTree.formCoord row 3 corner) = d.corners K (SignedTree.formCoord 0 3 corner) ∧
    0 ≤ d.corners K (SignedTree.formCoord row 1 corner) ∧
    0 ≤ d.corners K (SignedTree.formCoord row 2 corner) :=
  (modeResiduals_iff _ _ _ _).1 (h K row corner)

private theorem corners_checked (M : CellMesh) (d : Tables M.count modes) (h : d.Checks M.resolved)
    (K : Fin M.count) (row : Fin (modes+1)) (field : Fin 7) (corner : Fin 4) :
    |d.corners K (SignedTree.formCoord row field corner)| ≤ d.cap K ∧
    (d.cap K)⁻¹ ≤ d.corners K (SignedTree.formCoord row 3 corner) ∧
    |d.stretch K (vecCoord row)| ≤ d.cap K ∧
      stretchFloor (resolvedRow d.keys (M.resolved K) row) ≤ d.stretch K (vecCoord row) ∧ 0 < d.cap K :=
  (boundResiduals_iff _ _ _ _ _).1 (h K row field corner)

theorem Tables.cap_pos (M : CellMesh) (d : Tables M.count modes) (h : d.Checks M.resolved) (K : Fin M.count) :
    0 < d.cap K := (corners_checked M d h K 0 0 0).2.2.2.2

theorem Tables.value_abs_le (M : CellMesh) (d : Tables M.count modes) (h : d.Checks M.resolved)
    (K : Fin M.count) (geom : IsCellBox (M.box K)) (label : ℤ × ℤ) (field : Fin 7)
    {p : ℝ × ℝ} (inside : p ∈ (M.box K).rect) :
    |d.value K (M.box K) label field p| ≤ d.cap K := by
  apply abs_le.mpr
  exact fieldValue_bounds (d.corners K) (classRow d.keys label) field geom.r_order.2 geom.z_order.2 inside
    (fun j => abs_le.mp (corners_checked M d h K (classRow d.keys label) field j).1)

theorem Tables.length_bounds (M : CellMesh) (d : Tables M.count modes) (h : d.Checks M.resolved)
    (K : Fin M.count) (geom : IsCellBox (M.box K)) (label : ℤ × ℤ)
    {p : ℝ × ℝ} (inside : p ∈ (M.box K).rect) :
    (d.cap K)⁻¹ ≤ (d.modeCharges K (M.box K)).length label p ∧
      (d.modeCharges K (M.box K)).length label p ≤ d.cap K := by
  exact fieldValue_bounds (d.corners K) (classRow d.keys label) 3 geom.r_order.2 geom.z_order.2 inside
    (fun j => ⟨(corners_checked M d h K (classRow d.keys label) 3 j).2.1,
      le_trans (le_abs_self _) (corners_checked M d h K (classRow d.keys label) 3 j).1⟩)

theorem Tables.stretch_abs_le (M : CellMesh) (d : Tables M.count modes) (h : d.Checks M.resolved)
    (K : Fin M.count) (label : ℤ × ℤ) : |(d.entryCharges K (M.box K) label).stretchConst| ≤ d.cap K :=
  (corners_checked M d h K (classRow d.keys label) 0 0).2.2.1

theorem Tables.stretch_nonneg (M : CellMesh) (d : Tables M.count modes) (h : d.Checks M.resolved)
    (K : Fin M.count) (label : ℤ × ℤ) : 0 ≤ (d.entryCharges K (M.box K) label).stretchConst := by
  have hf : 0 ≤ stretchFloor (resolvedRow d.keys (M.resolved K) (classRow d.keys label)) := by
    unfold stretchFloor
    split <;> positivity
  exact hf.trans (corners_checked M d h K (classRow d.keys label) 0 0).2.2.2.1

theorem Tables.stretch_unresolved (M : CellMesh) (d : Tables M.count modes) (h : d.Checks M.resolved)
    (K : Fin M.count) (label : ℤ × ℤ) (unresolved : label ∉ M.resolved K) :
    Real.sqrt (7/2) ≤ (d.entryCharges K (M.box K) label).stretchConst := by
  have checked := (corners_checked M d h K (classRow d.keys label) 0 0).2.2.2.1
  rw [unresolved_row _ _ _ unresolved] at checked
  exact checked

theorem Tables.value_continuous (d : Tables cells modes) (K : Fin cells) (B : CellBox)
    (label : ℤ × ℤ) (field : Fin 7) : Continuous (d.value K B label field) :=
  fieldValue_continuous (d.corners K) (classRow d.keys label) field B.r₁ B.r₂ B.z₁ B.z₂

theorem Tables.mode_length_common (d : Tables cells modes) (h : d.ModeChecks) (K : Fin cells) (B : CellBox)
    (ι α : ℤ × ℤ) (p : ℝ × ℝ) : (d.modeCharges K B).length ι p = (d.modeCharges K B).length α p := by
  have cornerAt (row : Fin (modes+1)) (j : Fin 4) := (mode_checked d h K row j).1
  have lengthAt (row : Fin (modes+1)) :
      fieldValue (d.corners K) row 3 B.r₁ B.r₂ B.z₁ B.z₂ p =
        fieldValue (d.corners K) 0 3 B.r₁ B.r₂ B.z₁ B.z₂ p := by
    unfold fieldValue
    simp only [cornerAt row]
  exact (lengthAt _).trans (lengthAt _).symm

theorem Tables.mode_charges_nonneg (M : CellMesh) (d : Tables M.count modes) (h : d.Checks M.resolved)
    (mode : d.ModeChecks) (K : Fin M.count) (geom : IsCellBox (M.box K)) (ι : ℤ × ℤ)
    {p : ℝ × ℝ} (hp : p ∈ (M.box K).rect) :
    0 ≤ (d.modeCharges K (M.box K)).product ι p ∧ 0 ≤ (d.modeCharges K (M.box K)).gradient ι p := by
  let row := classRow d.keys ι
  have upper (f : Fin 7) (j : Fin 4) : d.corners K (SignedTree.formCoord row f j) ≤ d.cap K :=
    (le_abs_self _).trans (corners_checked M d h K row f j).1
  exact ⟨(fieldValue_bounds (d.corners K) row 1 geom.r_order.2 geom.z_order.2 hp
    (fun j => ⟨(mode_checked d mode K row j).2.1, upper 1 j⟩)).1,
    (fieldValue_bounds (d.corners K) row 2 geom.r_order.2 geom.z_order.2 hp
    (fun j => ⟨(mode_checked d mode K row j).2.2, upper 2 j⟩)).1⟩

/-- Install the common cell charges in the data used throughout the paper. -/
def withModeCharges (D : CellLayerData k C nE nM) (d : Tables D.mesh.count modes) : CellLayerData k C nE nM :=
  { D with charges := fun
    | none => D.charges none
    | some K => d.modeCharges K (D.mesh.box K) }

/-- The algebraic clauses of the paper's region charge bound on the decoded cell. -/
theorem withModeCharges_facts (D : CellLayerData k C nE nM) (d : Tables D.mesh.count modes)
    (mesh : IsCellMesh D.mesh) (h : d.Checks D.mesh.resolved) (mode : d.ModeChecks) (K : Fin D.mesh.count) :
    let ch := (withModeCharges D d).charges (some K)
    (∀ ι α, ∀ p ∈ (D.mesh.box K).rect, ch.length ι p = ch.length α p) ∧
    (∀ ι, ∀ p ∈ (D.mesh.box K).rect, 0 < ch.length ι p) ∧
    ∀ ι, ∀ p ∈ (D.mesh.box K).rect, 0 ≤ ch.product ι p ∧ 0 ≤ ch.gradient ι p := by
  refine ⟨fun ι α p _ => d.mode_length_common mode K (D.mesh.box K) ι α p, ?_, ?_⟩
  · intro ι p hp
    exact (inv_pos.mpr (Tables.cap_pos D.mesh d h K)).trans_le
      (Tables.length_bounds D.mesh d h K (mesh.box_valid K) ι hp).1
  · intro ι p hp
    exact Tables.mode_charges_nonneg D.mesh d h mode K (mesh.box_valid K) ι hp

/-- Install the shared mode and entry charges together with the finite pair-slack data. -/
def withEntryData (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (d : Tables D.mesh.count modes) (pair : PairSlackTables D.mesh.count R.pairLabels) :
    CellCalculus.CellCalculusEntry (withModeCharges D d) :=
  { R with
    entryCharges := fun K => d.entryCharges K (D.mesh.box K)
    pairSlackLabels := pair.labelsAt
    pairSlackWeight := pair.weightAt
    kappaCost := pair.kappaAt }

/-- The bounds on the finite table prove regularity at every integer label, including the default. -/
theorem entryChargesRegular_of_matches (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (d : Tables D.mesh.count modes) (mesh : IsCellMesh D.mesh) (checks : d.Checks D.mesh.resolved)
    (sameMode : ∀ K, D.charges (some K) = d.modeCharges K (D.mesh.box K))
    (sameEntry : ∀ K, R.entryCharges K = d.entryCharges K (D.mesh.box K)) :
    Assembly.EntryChargesRegular D R := by
  constructor
  · intro K ι
    simp only [sameMode, sameEntry]
    exact ⟨(d.value_continuous K (D.mesh.box K) ι 4).aestronglyMeasurable,
      (d.value_continuous K (D.mesh.box K) ι 5).aestronglyMeasurable,
      (d.value_continuous K (D.mesh.box K) ι 6).aestronglyMeasurable,
      (d.value_continuous K (D.mesh.box K) ι 0).aestronglyMeasurable,
      (d.value_continuous K (D.mesh.box K) ι 1).aestronglyMeasurable,
      (d.value_continuous K (D.mesh.box K) ι 2).aestronglyMeasurable,
      (d.value_continuous K (D.mesh.box K) ι 3).aestronglyMeasurable⟩
  · intro K
    refine ⟨d.cap K, fun ι p hp => ?_⟩
    simp only [sameMode, sameEntry]
    have field (j : Fin 7) := Tables.value_abs_le D.mesh d checks K (mesh.box_valid K) ι j hp
    have len := Tables.length_bounds D.mesh d checks K (mesh.box_valid K) ι hp
    exact ⟨field 4, field 5, field 6, Tables.stretch_abs_le D.mesh d checks K ι,
      field 0, field 1, field 2, len.1, len.2⟩

theorem entryChargesRegular_of_checks (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (d : Tables D.mesh.count modes) (pair : PairSlackTables D.mesh.count R.pairLabels)
    (mesh : IsCellMesh D.mesh) (checks : d.Checks D.mesh.resolved) :
    Assembly.EntryChargesRegular (withModeCharges D d) (withEntryData D R d pair) :=
  entryChargesRegular_of_matches _ _ d mesh checks (fun _ => rfl) (fun _ => rfl)

theorem withEntryData_stretch_unresolved (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (d : Tables D.mesh.count modes) (pair : PairSlackTables D.mesh.count R.pairLabels)
    (checks : d.Checks D.mesh.resolved) (K : Fin D.mesh.count) (ι : ℤ × ℤ) (hι : ι ∉ D.mesh.resolved K) :
    Real.sqrt (7/2) ≤ ((withEntryData D R d pair).entryCharges K ι).stretchConst :=
  Tables.stretch_unresolved D.mesh d checks K ι hι

/-- A decoded entry covers the matching decoded mode on the cell's physical box. -/
theorem withEntryData_covers (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (d : Tables D.mesh.count modes) (pair : PairSlackTables D.mesh.count R.pairLabels)
    (mesh : IsCellMesh D.mesh) (checks : d.Checks D.mesh.resolved) (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    ((withEntryData D R d pair).entryCharges K ι).Covers ((withModeCharges D d).charges (some K))
      {ι} (D.mesh.box K).rect := by
  refine ⟨Tables.stretch_nonneg D.mesh d checks K ι, ?_⟩
  intro α hα p hp
  have id : α = ι := Set.mem_singleton_iff.mp hα
  subst α
  exact ⟨le_rfl, le_rfl, le_rfl, rfl, (inv_pos.mpr (Tables.cap_pos D.mesh d checks K)).trans_le
    (Tables.length_bounds D.mesh d checks K (mesh.box_valid K) ι hp).1⟩

theorem withEntryData_pair_bounds (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (d : Tables D.mesh.count modes) (pair : PairSlackTables D.mesh.count R.pairLabels) (checks : pair.Checks) :
    let S := withEntryData D R d pair
    (∀ K, S.pairSlackLabels K ⊆ S.pairLabels) ∧
    (∀ K ι, ι ∈ S.pairSlackLabels K → 0 < S.pairSlackWeight K ι) ∧
    (∀ K, 0 ≤ S.kappaCost K) :=
  ⟨pair.labelsAt_subset, pair.weightAt_pos checks, pair.kappaAt_nonneg checks⟩

end
end AlpogeBuckmaster.Translation.EntryChargeData
