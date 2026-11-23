import Auxiliary.AssemblyEliminationChecks
import Translation.AssemblyEliminationMatrices
import Translation.AssemblyEliminationRange
import Translation.AssemblyEliminationTail

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open Breakdown.CertCell Assembly CellCalculus Breakdown.CellCert.CellFormula NumericalCertificates
open Matrix RealNode ComplexNode
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

private theorem form_real_input {V : Type} [Fintype V] (A : Matrix V V ℂ) (x : V → ℝ) :
    quadFormValue (A.map fun a => (a.re : ℂ)) (fun i => (x i : ℂ)) =
      quadFormValue A (fun i => (x i : ℂ)) := by
  simp [quadFormValue, dotProduct, mulVec, Finset.mul_sum, Complex.mul_re, Complex.mul_im]

private abbrev Passes (c : Certificate P T) (w : Tensor P) :=
  ∀ xs, c.premise.Mem w xs → c.conclusion.Mem w xs

/-- Coefficients and matrix tables on the same finite coordinate axes as the
paper's cell. The columns of range must cover all admitted vectors. -/
structure EliminationTables (K : Fin D.mesh.count) (B : CellBlocks (CellVars D R K)) where
  degree : ℕ
  width : ℕ
  fields : BandFields (CellVars D R K) B.rowCount degree
  range : Matrix (CellVars D R K) (Fin width) ℂ
  cellForm : Matrix (CellVars D R K) (CellVars D R K) ℂ
  energyLeaf : Matrix (CellVars D R K) (CellVars D R K) ℂ
  rowInverse : Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ

namespace EliminationTables

variable {K : Fin D.mesh.count} {B : CellBlocks (CellVars D R K)}

def remainder (t : EliminationTables K B) :
    Matrix (CellVars D R K) (CellVars D R K) ℂ :=
  B.potentialKept + B.pairingKept - B.top + bandMatrix D K B t.fields +
    eliminatedRowMatrix D K B t.fields t.rowInverse - (t.cellForm - t.energyLeaf)

def rowDominance (t : EliminationTables K B) : Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ :=
  B.rowFull - B.rowWeight - ((1 - (B.bandSlack : ℂ))⁻¹) • finiteBandGram D K B t.fields

structure Linked (t : EliminationTables K B) (S : (CellVars D R K → ℂ) → Prop) : Prop where
  fields : t.fields.Matches (B := B) (D.mesh.box K) (D.mesh.band K)
  range : ∀ x, S x → ∃ z : Fin t.width → ℝ, x = t.range *ᵥ (fun i => (z i : ℂ))
  cellForm : t.cellForm = R.cellForm K
  energyLeaf : t.energyLeaf = energyLeafForm D R K
  inverse : B.rowFull * t.rowInverse = 1

/-- Use the canonical real columns of the tree-row entry for the elimination test. -/
theorem linked_onRowRange {T : TreeEntry D R} (t : EliminationTables K B) (W : RowEntry D R T)
    (e : RangeColumn T K ≃ Fin t.width)
    (columns : t.range = (rowRangeMatrix W K).submatrix id e.symm)
    (fields : t.fields.Matches (B := B) (D.mesh.box K) (D.mesh.band K))
    (cellForm : t.cellForm = R.cellForm K) (energyLeaf : t.energyLeaf = energyLeafForm D R K)
    (inverse : B.rowFull * t.rowInverse = 1) :
    t.Linked (InRowRange W K) := by
  refine ⟨fields, ?_, cellForm, energyLeaf, inverse⟩
  rw [columns]
  exact fun x hx => rowRange_covers W K e x hx

/-- The two quadratic residuals are tested on finite coefficient vectors and
the remaining checks use the entries of the actual cell block. -/
structure Checked (t : EliminationTables K B) : Prop where
  residual : Passes (weakForm t.width) (matrixTable (Equiv.refl _) ((t.rangeᴴ * t.remainder * t.range).map fun a => (a.re : ℂ)))
  gradWeight : ∀ ι ∈ D.mesh.band K, Passes (positiveTable 9) (fun o => B.bandWeight ι (gradSlot (o 0)))
  velWeight : ∀ ι ∈ D.mesh.band K, Passes (weakTable 3) (fun o => B.bandWeight ι ⟨9 + (o 0).val, by
    have bound : (o 0).val < 3 := (o 0).isLt
    omega⟩)
  turns : ∀ ι ∈ D.mesh.band K, labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1
  slack : Passes (weakTable 1) (fun _ => B.bandSlack)
  slackLt : Passes (positiveTable 1) (fun _ => 1 - B.bandSlack)
  zeroError : B.bandSlack = 0 → ∀ ι ∈ D.mesh.band K, ∀ j (u : Fin t.width),
    (∑ v, t.range v u • t.fields.errorPoly (D.mesh.box K) (labelAzimuth D.azimuthOrder ι) ι
      (B.bandWeight ι (gradSlot j)) v j) = 0
  rowWeightHermitian : B.rowWeight.IsHermitian
  rowWeight : Passes (positiveForm B.rowCount) (matrixTable (Equiv.refl _) B.rowWeight)
  dominanceHermitian : t.rowDominance.IsHermitian
  dominance : Passes (weakForm B.rowCount) (matrixTable (Equiv.refl _) t.rowDominance)

end EliminationTables

theorem eliminationConditions_of_checks (A : AssemblyEntry D R)
    (S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop)
    (mesh : IsCellMesh D.mesh)
    (t : ∀ K, EliminationTables K (A.blocks K))
    (linked : ∀ K, (t K).Linked (S K))
    (check : ∀ K, (t K).Checked) : EliminationConditions D R A S := by
  refine ⟨mesh, ?_, ?_, fun K => (check K).turns, ?_, ?_, ?_, ?_, ?_⟩
  · intro K x admitted
    obtain ⟨z, hz⟩ := (linked K).range x admitted
    have h := matrix_nonneg (Equiv.refl _) _ (check K).residual (fun i => (z i : ℂ))
    rw [form_real_input, form_restrict, ← hz] at h
    have inv := Matrix.inv_eq_right_inv (linked K).inverse
    simp only [EliminationTables.remainder, (linked K).cellForm, (linked K).energyLeaf, ← inv,
      form_add, form_sub, bandMatrix_value K _ _ (mesh.box_valid K) (linked K).fields,
      eliminatedRowMatrix_value K _ _ (mesh.box_valid K) (linked K).fields] at h
    rw [form_sub]
    exact sub_nonneg.mp h
  · intro K ι hi
    exact ⟨fun j => positiveTable_pos ⟨_, (check K).gradWeight ι hi⟩ j,
      fun j => weakTable_nonneg ⟨_, (check K).velWeight ι hi⟩ j⟩
  · intro K
    exact ⟨weakTable_nonneg ⟨_, (check K).slack⟩ 0,
      sub_pos.mp (positiveTable_pos ⟨_, (check K).slackLt⟩ 0)⟩
  · intro K zero ι hi x admitted p j
    obtain ⟨z, rfl⟩ := (linked K).range x admitted
    apply sub_eq_zero.mp
    rw [bandError_eval K _ (linked K).fields (mesh.box_valid K) ι hi]
    exact coeffColumn_zero _ _ _ ((check K).zeroError zero ι hi j) (fun i => (z i : ℂ)) p
  · intro K ι hi j
    exact BandFields.bounded K (t K).fields (linked K).fields ι hi j
  · intro K
    exact positiveForm_posDef ⟨_, (check K).rowWeight⟩ (check K).rowWeightHermitian
  · intro K
    have h := posSemidef_of_nonneg (t K).rowDominance (check K).dominanceHermitian
      (matrix_nonneg (Equiv.refl _) _ (check K).dominance)
    simpa only [EliminationTables.rowDominance,
      finiteBandGram_eq K _ _ (mesh.box_valid K) (linked K).fields] using h

end
end AlpogeBuckmaster.Translation.AssemblyElimination
