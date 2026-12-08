import Translation.CellCalculusLayoutParam
import Translation.CellCalculusRecordCredit

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell CellCalculus
noncomputable section

def project (f : TensorMap [P] [Q]) (w : Tensor P) : Tensor Q :=
  (f.eval (.cons w .nil)).get .here

/-- The native finite index types depend on the row mesh metadata. Only the
values in the layouts depend on the candidate's walls. -/
private abbrev skeletonRow (s : RowShift.Layout n) : Tensor (RowShift.Data s) := fun _ => 0

abbrev NativeVar (s : RowShift.Layout n) (K : Fin n) :=
  Σ ι : (s.mesh.cells K).resolved, (CellCalculusLayout.layout s (skeletonRow s) K ι.1).Datum

abbrev Native (s : RowShift.Layout n) (ports : Fin n → ℕ) (k : ℕ) (K : Fin n) :=
  (NativeVar s K ⊕ Fin (ports K)) ⊕ (Fin k ⊕ Fin k)

/-- Native cell and patch indices are shared by the forms and the later tree
certificate. Static choices only identify rows, labels and incidences. -/
structure Layout (P : TensorTy) (s : RowShift.Layout n) (k : ℕ) where
  rowView : TensorMap [P] [RowShift.Data s]
  params : CellCalculusLayout.ParamPlan s (skeletonRow s)
  ports : Fin n → ℕ
  portKey : ∀ K, Fin (ports K) → ℕ
  rowCount : Fin n → ℕ
  cellRow : ∀ K, Native s ports k K ≃ Fin (rowCount K)
  embeddingCount : ℕ
  embeddingRow : (Σ K, Native s ports k K) ≃ Fin embeddingCount
  cellForm : ∀ K, TensorMap [P] [CMat (rowCount K) (rowCount K)]
  patchCount : ℕ
  patch : Fin patchCount → PatchLayout P
  creditOwner : ∀ j, Fin (patch j).dataCount → Fin n
  creditCoord : ∀ j d, NativeVar s (creditOwner j d)

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

def Layout.rowData (l : Layout P s k) (w : Tensor P) : Tensor (RowShift.Data s) := project l.rowView w

def Layout.mesh (l : Layout P s k) (w : Tensor P) : CellMesh :=
  CellCalculusLayout.mesh s (l.rowData w)

private theorem relationIndex_eq (s : RowShift.Layout n) (u v : Tensor (RowShift.Data s))
    (K : Fin n) (ι : ℤ × ℤ) :
    (CellCalculusLayout.layout s u K ι).RelIndex = (CellCalculusLayout.layout s v K ι).RelIndex := by
  simp only [Breakdown.CellCert.CellFormula.CellLayout.RelIndex, CellCalculusLayout.layout,
    CellCalculusLayout.modeLayout, CellCalculusLayout.mesh, CellMesh.decodeMesh]

private theorem datum_eq (s : RowShift.Layout n) (u v : Tensor (RowShift.Data s))
    (K : Fin n) (ι : ℤ × ℤ) :
    (CellCalculusLayout.layout s u K ι).Datum = (CellCalculusLayout.layout s v K ι).Datum := by
  simp only [Breakdown.CellCert.CellFormula.CellLayout.Datum, CellCalculusLayout.layout,
    CellCalculusLayout.modeLayout, CellCalculusLayout.mesh, CellMesh.decodeMesh]

def Layout.plan (l : Layout P s k) (w : Tensor P) : CellCalculusLayout.ParamPlan s (l.rowData w) where
  rows := l.params.rows
  selection K ι :=
    let base := l.params.selection K ι
    let datum := (Equiv.cast (datum_eq s (skeletonRow s) (l.rowData w) K ι.1)).toEmbedding
    { selection := fun i => cast (relationIndex_eq s (skeletonRow s) (l.rowData w) K ι.1) (base.selection i)
      solved := base.solved.trans datum
      skeleton := base.skeleton.map datum }

def Layout.layouts (l : Layout P s k) (w : Tensor P) (K : Fin n) : CellModeLayouts :=
  CellCalculusLayout.modeLayouts s (l.rowData w) (l.plan w) K

def Layout.form (l : Layout P s k) (w : Tensor P) (K : Fin n) :
    Matrix (Native s l.ports k K) (Native s l.ports k K) ℂ :=
  fun a b => project (l.cellForm K) w (pairCoord (l.cellRow K a) (l.cellRow K b))

/-- Read the original matrix at the exact coordinates used by the tree. -/
theorem Layout.form_at (l : Layout P s k) (w : Tensor P) (K : Fin n)
    (a b : Native s l.ports k K) :
    l.form w K a b = project (l.cellForm K) w (pairCoord (l.cellRow K a) (l.cellRow K b)) := rfl

/-- The paper's entry fields have only the mesh and the parameter count as
indices. Holding those indices separately permits transport to an assembled
cell-layer record without rebuilding any numerical inputs. -/
structure Fields (k : ℕ) (M : CellMesh) where
  layouts : Fin M.count → CellModeLayouts
  leaves : Fin M.count → LeafValues
  boxConstants : Fin M.count → BoxConstants
  high : Fin M.count → CellModelHigh
  long : Fin M.count → CellModelLong
  entryCharges : Fin M.count → ℤ × ℤ → TailBand.EntryCharges
  pairLabels : Finset (ℤ × ℤ)
  pairProfile : Fin M.count → Fin k ⊕ Fin k → ℤ × ℤ → ℝ × ℝ → Fin 3 → Fin 3 → ℂ
  portCount : Fin M.count → ℕ
  portKey : ∀ K, Fin (portCount K) → ℕ
  cellForm : ∀ K, Matrix (CellIndex M K (layouts K) (portCount K) k)
    (CellIndex M K (layouts K) (portCount K) k) ℂ
  pairSlackLabels : Fin M.count → Finset (ℤ × ℤ)
  pairSlackWeight : Fin M.count → ℤ × ℤ → ℝ
  kappaCost : Fin M.count → ℝ
  creditCount : ℕ
  creditPatch : Fin creditCount → Bridge.CreditPatch
  creditOwner : ∀ j, Fin (creditPatch j).dataCount → Fin M.count
  creditCoord : ∀ j d, CellVar M (creditOwner j d) (layouts (creditOwner j d))

/-- Decode on the paper's assembled layer using the original mesh indices. -/
def Fields.toPaper {M : CellMesh} (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) : CellCalculusEntry D := by
  subst M
  exact ⟨f.layouts, f.leaves, f.boxConstants, f.high, f.long, f.entryCharges, f.pairLabels,
    f.pairProfile, f.portCount, f.portKey, f.cellForm, f.pairSlackLabels, f.pairSlackWeight,
    f.kappaCost, f.creditCount, f.creditPatch, f.creditOwner, f.creditCoord⟩

/-- Projection identities used by the analytic cell conditions. -/
theorem Fields.toPaper_at {M : CellMesh} (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) (K : Fin D.mesh.count) :
    let R := f.toPaper D same
    let i := Fin.cast (congrArg CellMesh.count same).symm K
    R.layouts K = f.layouts i ∧ R.leaves K = f.leaves i ∧ R.boxConstants K = f.boxConstants i ∧
      R.high K = f.high i ∧ R.long K = f.long i ∧ R.pairProfile K = f.pairProfile i := by
  subst M
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Layout.cellVar_eq (l : Layout P s k) (w : Tensor P) (K : Fin n) :
    CellVar (l.mesh w) K (l.layouts w K) = NativeVar s K := by
  simp only [CellVar, NativeVar, Layout.mesh, Layout.layouts, CellCalculusLayout.modeLayouts,
    CellCalculusLayout.mesh, CellMesh.decodeMesh, datum_eq s (l.rowData w) (skeletonRow s)]

/-- The finite native coordinates in a cell index use only mesh metadata
and the layout counts. They are independent of the candidate's walls. -/
theorem Layout.cellIndex_eq (l : Layout P s k) (w : Tensor P) (K : Fin n) :
    CellIndex (l.mesh w) K (l.layouts w K) (l.ports K) k = Native s l.ports k K :=
  congrArg (fun V : Type => (V ⊕ Fin (l.ports K)) ⊕ (Fin k ⊕ Fin k)) (l.cellVar_eq w K)

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
