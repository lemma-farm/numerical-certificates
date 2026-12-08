import Translation.CellCalculusRecord

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell CellCalculus
noncomputable section

variable {M : CellMesh} {P : TensorTy} {s : RowShift.Layout n}

def Fields.paperRow (f : Fields k M) (D : CellLayerData k C nE nM) (same : M = D.mesh)
    (K : Fin D.mesh.count) :
    let R := f.toPaper D same
    let i := K.cast (congrArg CellMesh.count same).symm
    CellIndex D.mesh K (R.layouts K) (R.portCount K) k ≃
      CellIndex M i (f.layouts i) (f.portCount i) k := by
  subst M
  exact Equiv.refl _

theorem Fields.paperRow_form (f : Fields k M) (D : CellLayerData k C nE nM) (same : M = D.mesh)
    (K : Fin D.mesh.count) :
    let R := f.toPaper D same
    let i := K.cast (congrArg CellMesh.count same).symm
    ∀ a b, R.cellForm K a b = f.cellForm i (f.paperRow D same K a) (f.paperRow D same K b) := by
  subst M
  exact fun _ _ => rfl

def Fields.paperEmbedding (f : Fields k M) (D : CellLayerData k C nE nM) (same : M = D.mesh) :
    let R := f.toPaper D same
    (Σ K, CellIndex D.mesh K (R.layouts K) (R.portCount K) k) ≃
      (Σ i, CellIndex M i (f.layouts i) (f.portCount i) k) := by
  subst M
  exact Equiv.refl _

/-- The signed-tree rows and the native form use one coordinate dictionary. -/
def FiniteLayout.paperRow (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) :
    let Q := l.withCharges w D same
    let R := l.decode w D same
    CellIndex Q.mesh K (R.layouts K) (R.portCount K) k ≃
      Fin (l.rowCount (K.cast (congrArg CellMesh.count same).symm)) :=
  let i := K.cast (congrArg CellMesh.count same).symm
  (((l.fields w D same).paperRow (l.withCharges w D same) same K).trans
    (Equiv.cast (l.toLayout.cellIndex_eq w i))).trans (l.cellRow i)

def FiniteLayout.paperEmbedding (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) :
    let Q := l.withCharges w D same
    let R := l.decode w D same
    (Σ K, CellIndex Q.mesh K (R.layouts K) (R.portCount K) k) ≃ Fin l.embeddingCount :=
  (((l.fields w D same).paperEmbedding (l.withCharges w D same) same).trans
    (Equiv.sigmaCongrRight (fun i => Equiv.cast (l.toLayout.cellIndex_eq w i)))).trans l.embeddingRow

private theorem Fields.pairLabels_eq (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) : (f.toPaper D same).pairLabels = f.pairLabels := by
  subst M
  rfl

theorem FiniteLayout.profile_eq (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) :
    (l.decode w D same).pairProfile K = (l.profiles w (l.withCharges w D same) same).decode K := by
  let Q := l.withCharges w D same
  let F := l.fields w D same
  let A := l.profiles w Q same
  change (F.toPaper Q same).pairProfile K = A.decode K
  let i := K.cast (congrArg CellMesh.count same).symm
  have casts : i.cast (congrArg CellMesh.count same) = K := Fin.ext rfl
  have eq := (F.toPaper_at Q same K).2.2.2.2.2
  change (F.toPaper Q same).pairProfile K = A.decode (i.cast (congrArg CellMesh.count same)) at eq
  exact eq.trans (congrArg A.decode casts)

/-- The polynomial profile table matches the fields used by the assembly. -/
theorem FiniteLayout.profile_matches (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) :
    (l.profiles w (l.withCharges w D same) same).Matches (l.decode w D same) := by
  let Q := l.withCharges w D same
  let F := l.fields w D same
  let A := l.profiles w Q same
  change A.Matches (F.toPaper Q same)
  exact ⟨(F.pairLabels_eq Q same).symm,fun K ι _ g p a b =>
    congrFun (congrFun (congrFun (congrFun (congrFun (l.profile_eq w D same K).symm g) ι) p) a) b⟩

private theorem Fields.pairSlack_toPaper (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh)
    (support : ∀ i, f.pairSlackLabels i ⊆ f.pairLabels)
    (weight : ∀ i ι, ι ∈ f.pairSlackLabels i → 0 < f.pairSlackWeight i ι)
    (cost : ∀ i, 0 ≤ f.kappaCost i) :
    let R := f.toPaper D same
    (∀ K, R.pairSlackLabels K ⊆ R.pairLabels) ∧
    (∀ K ι, ι ∈ R.pairSlackLabels K → 0 < R.pairSlackWeight K ι) ∧
    ∀ K, 0 ≤ R.kappaCost K := by
  subst M
  exact ⟨support,weight,cost⟩

/-- The exact decoded pairing support, positive slack and nonnegative cost
are checked on the finite rows. -/
theorem FiniteLayout.pairSlack_bounds (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (checks : (l.pairSlack w).Checks) :
    let R := l.decode w D same
    (∀ K, R.pairSlackLabels K ⊆ R.pairLabels) ∧
    (∀ K ι, ι ∈ R.pairSlackLabels K → 0 < R.pairSlackWeight K ι) ∧
    ∀ K, 0 ≤ R.kappaCost K :=
  (l.fields w D same).pairSlack_toPaper (l.withCharges w D same) same
    (l.pairSlack w).labelsAt_subset ((l.pairSlack w).weightAt_pos checks)
    ((l.pairSlack w).kappaAt_nonneg checks)

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
