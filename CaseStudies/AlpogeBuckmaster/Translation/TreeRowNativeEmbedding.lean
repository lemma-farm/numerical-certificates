import Translation.TreeRowNativeEmbeddingProgram
import Translation.TreeRowNativeAddress

namespace AlpogeBuckmaster.Translation.TreeRowNative.Plan
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell CellCalculus Assembly TreeCandidate.Program
open TreeCandidate
open CellCalculusRecord (FiniteLayout Fields Native)
open private pair_eta from Translation.TreeCandidate
open private embeddingDifference TreeRowConditions.RowLayout.port from Translation.TreeRowConditions
open private fieldEmbedding_at from Translation.TreeRowNativeAddress
open private code prescribed packed_eq embeddingView port from Translation.TreeRowNativeEmbeddingProgram
noncomputable section

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k} {p : Static.Plan l} (z : TreeRowNative.Plan p)

variable (w : Tensor Q) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
  (keys : p.KeyValues)

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  CellCalculusRecord.FiniteLayout.withCharges CellCalculusRecord.FiniteLayout.decodeWithPins
  CellCalculusRecord.FiniteLayout.fields CellCalculusRecord.FiniteLayout.decode CellCalculusRecord.withPinProfiles
  CellCalculusLayout.layout CellCalculusLayout.modeLayout

private theorem fieldPortCount {M : CellMesh} (F : Fields k M) (D : CellLayerData k C e m)
    (same : M = D.mesh) (K : Fin D.mesh.count) :
    (F.toPaper D same).portCount K = F.portCount (K.cast (congrArg CellMesh.count same).symm) := by
  subst M
  rfl

private theorem fieldPortKey {M : CellMesh} (F : Fields k M) (D : CellLayerData k C e m)
    (same : M = D.mesh) (K : Fin D.mesh.count) (j : Fin ((F.toPaper D same).portCount K)) :
    (F.toPaper D same).portKey K j = F.portKey (K.cast (congrArg CellMesh.count same).symm)
      (j.cast (fieldPortCount F D same K)) := by
  subst M
  rfl

private theorem fieldPortRow {M : CellMesh} (F : Fields k M) (D : CellLayerData k C e m)
    (same : M = D.mesh) (K : Fin D.mesh.count) (j : Fin ((F.toPaper D same).portCount K)) :
    F.paperRow D same K (.inl (.inr j)) = .inl (.inr (j.cast (fieldPortCount F D same K))) := by
  subst M
  rfl

private theorem fieldExtraRow {M : CellMesh} (F : Fields k M) (D : CellLayerData k C e m)
    (same : M = D.mesh) (K : Fin D.mesh.count) (j : Fin k ⊕ Fin k) :
    F.paperRow D same K (.inr j) = .inr j := by
  subst M
  rfl

private theorem castPortRow {A B : Type} (h : A = B) (m k : ℕ) (i : Fin m) :
    Equiv.cast (congrArg (fun A : Type => (A ⊕ Fin m) ⊕ (Fin k ⊕ Fin k)) h) (.inl (.inr i)) =
      .inl (.inr i) := by
  subst B
  rfl

private theorem castExtraRow {A B : Type} (h : A = B) (m k : ℕ) (i : Fin k ⊕ Fin k) :
    Equiv.cast (congrArg (fun A : Type => (A ⊕ Fin m) ⊕ (Fin k ⊕ Fin k)) h) (.inr i) = .inr i := by
  subst B
  rfl

local notation "R" => l.decodeWithPins w D same
local notation "S" => p.realize w D same keys

private abbrev portIndex (K : Fin D.mesh.count) (i : Fin ((R).portCount K)) :=
  i.cast (fieldPortCount (l.fields w D same) (l.withCharges w D same) same K)

set_option maxHeartbeats 650000 in
private theorem port_address (K : Fin D.mesh.count) (i : Fin ((R).portCount K)) :
    let K' := nativeCell l w D same K
    (S).embeddingRow ⟨K,.inl (.inr i)⟩ = l.embeddingRow ⟨K',.inl (.inr (portIndex w D same K i))⟩ := by
  intro K'
  let F := l.fields w D same
  let X := l.withCharges w D same
  let lift := Equiv.sigmaCongrRight (fun K : Fin n => Equiv.cast (l.toLayout.cellIndex_eq w K))
  change l.embeddingRow (lift (F.paperEmbedding X same ⟨K,.inl (.inr i)⟩)) = _
  rw [fieldEmbedding_at F X same K]
  change l.embeddingRow ⟨K', Equiv.cast (l.toLayout.cellIndex_eq w K')
    (F.paperRow X same K (.inl (.inr i)))⟩ = _
  rw [fieldPortRow F X same K]
  exact congrArg (fun x => l.embeddingRow ⟨K',x⟩)
    (castPortRow (l.toLayout.cellVar_eq w K') (l.ports K') k _)

set_option maxHeartbeats 650000 in
private theorem extra_address (K : Fin D.mesh.count) (i : Fin k ⊕ Fin k) :
    (S).embeddingRow ⟨K,.inr i⟩ = l.embeddingRow ⟨nativeCell l w D same K,.inr i⟩ := by
  let K' := nativeCell l w D same K
  let F := l.fields w D same
  let X := l.withCharges w D same
  let lift := Equiv.sigmaCongrRight (fun K : Fin n => Equiv.cast (l.toLayout.cellIndex_eq w K))
  change l.embeddingRow (lift (F.paperEmbedding X same ⟨K,.inr i⟩)) = _
  rw [fieldEmbedding_at F X same K]
  change l.embeddingRow ⟨K', Equiv.cast (l.toLayout.cellIndex_eq w K') (F.paperRow X same K (.inr i))⟩ = _
  rw [fieldExtraRow F X same K]
  exact congrArg (fun x => l.embeddingRow ⟨K',x⟩)
    (castExtraRow (l.toLayout.cellVar_eq w K') (l.ports K') k i)

variable (tree : Values P p.Data) (v : Tensor P)
local notation "data" => Packed.tables S (p.codes w D same keys) (read tree v)

private theorem checked_at (pass : ∀ ε > 0, (z.embeddingRegion tree).Mem v (tests (fun _ => 0) ε))
    (K : Fin n) (b : Native shift l.ports k K) (j : Fin p.slaved ⊕ Fin p.free)
    (h : (prescribed z K b j).2 = 1) :
    (data).embedding (pairCoord (l.embeddingRow ⟨K,b⟩) (finSumFinEquiv j)) =
      ⟨(prescribed z K b j).1.1,(prescribed z K b j).1.2⟩ := by
  let index := l.embeddingRow ⟨K,b⟩
  let col := finSumFinEquiv j
  have eq : code z index col = prescribed z K b j := by
    change prescribed z (l.embeddingRow.symm (l.embeddingRow ⟨K,b⟩)).1
      (l.embeddingRow.symm (l.embeddingRow ⟨K,b⟩)).2 (finSumFinEquiv.symm (finSumFinEquiv j)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have chk := packed_eq z tree v pass index col (eq ▸ h)
  rw [eq] at chk
  have map : read (embeddingView tree) v (pairCoord index col) =
      (data).embedding (pairCoord index col) :=
    congrFun (read_pipeMaps tree (Packed.embeddingMap S (p.codes w D same keys)) v) _
  exact map.symm.trans chk

private theorem unitEntry {width : ℕ} (slot j : Fin width) :
    (⟨↑(if j = slot then (1 : ℤ) else 0), 0⟩ : ℂ) =
      @ite ℂ (j = slot) (Classical.propDecidable _) 1 0 := by
  by_cases chosen : j = slot <;> apply Complex.ext <;> norm_num [chosen]

private def portValue {width : ℕ} (parts : Fin width × Option (Fin width) × Bool)
    (j : Fin width) : ℂ :=
  (@ite ℂ (j = parts.1) (Classical.propDecidable _) 1 0) +
    (@ite ℂ (parts.2.1 = some j) (Classical.propDecidable _)
      (if parts.2.2 then -Complex.I else Complex.I) 0)

private theorem portEntry {width : ℕ} (parts : Fin width × Option (Fin width) × Bool) (j : Fin width) :
    (⟨↑(if j = parts.1 then (1 : ℤ) else 0),
      ↑(if parts.2.1 = some j then if parts.2.2 then (-1 : ℤ) else 1 else 0)⟩ : ℂ) = portValue parts j := by
  unfold portValue
  by_cases re : j = parts.1
  · simp only [ite_eq_left re]
    by_cases im : parts.2.1 = some j <;> cases sign : parts.2.2 <;>
      apply Complex.ext <;> norm_num [im, sign]
  · simp only [ite_eq_right re]
    by_cases im : parts.2.1 = some j <;> cases sign : parts.2.2 <;>
      apply Complex.ext <;> norm_num [im, sign]

set_option maxHeartbeats 700000 in
private theorem row_at (m : Sources z P)
    (pass : ∀ ε > 0, (z.embeddingRegion tree).Mem v (tests (fun _ => 0) ε))
    (K : Fin D.mesh.count) (b : SignedTree.CellRow R K) (j : Fin p.slaved ⊕ Fin p.free) :
    let r := z.decode w D same m v keys data
    (data).embedding (pairCoord ((S).embeddingRow ⟨K,b⟩) (finSumFinEquiv j)) =
      (TreeRowConditions.decodeRows S data r).rowEmbed K b j := by
  intro r
  let K' := nativeCell l w D same K
  have passAt := checked_at z w D same keys tree v pass K'
  rcases b with (b | i) | (i | i)
  · rcases j with j | j
    · simp only [RowEntry.rowEmbed, RowEntry.rowVec, TreeRowConditions.decodeRows]
      exact (ite_eq_left (Finset.mem_univ j)).symm
    · have eq := datum_embedding l w D same K b
      change (S).embeddingRow ⟨K,.inl (.inl b)⟩ = _ at eq
      rw [eq]
      exact passAt (.inl (.inl (datumEquiv l w D same K b))) (.inr j) rfl
  · rw [port_address w D same keys K i]
    let i' := portIndex w D same K i
    rcases j with j | j
    · exact passAt (.inl (.inr i')) (.inl j) rfl
    · have key : (R).portKey K i = l.portKey K' i' :=
        fieldPortKey (l.fields w D same) (l.withCharges w D same) same K i
      apply (passAt (.inl (.inr i')) (.inr j) rfl).trans
      simp only [prescribed, RowEntry.rowEmbed, TreeRowConditions.decodeRows, r, Plan.decode,
        TreeRowConditions.RowLayout.port]
      refine (portEntry (port z (l.portKey K' i')) j).trans
        ((congrArg (fun address => portValue (port z address) j) key.symm).trans ?_)
      unfold portValue port
      congr
  · rw [extra_address w D same keys K (.inl i)]
    rcases j with j | j
    · apply (passAt (.inr (.inl i)) (.inl j) rfl).trans
      simp only [prescribed, RowEntry.rowEmbed, TreeRowConditions.decodeRows, r, Plan.decode]
      exact unitEntry (z.kappa i) j
    · exact passAt (.inr (.inl i)) (.inr j) rfl
  · rw [extra_address w D same keys K (.inr i)]
    rcases j with j | j
    · exact passAt (.inr (.inr i)) (.inl j) rfl
    · apply (passAt (.inr (.inr i)) (.inr j) rfl).trans
      simp only [prescribed, RowEntry.rowEmbed, TreeRowConditions.decodeRows, r, Plan.decode]
      exact unitEntry (z.zeta i) j

set_option maxHeartbeats 800000 in
/-- Replay the complete packed embedding test on the exact row decoder. -/
theorem embedding_of_mem {P : TensorTy} (tree : Values P p.Data) (v : Tensor P) (m : Sources z P)
    (pass : ∀ ε > 0, (z.embeddingRegion tree).Mem v (tests (fun _ => 0) ε)) :
    let s := p.realize w D same keys
    let d := Packed.tables s (p.codes w D same keys) (read tree v)
    let r := z.decode w D same m v keys d
    TreeGauge.EntriesVanish (embeddingDifference s d r) := by
  intro s d r
  have eq : embeddingDifference s d r = fun _ => 0 := by
    funext o
    let i := s.embeddingRow.symm (o 0)
    let j := finSumFinEquiv.symm (o 1)
    have ri : s.embeddingRow i = o 0 := s.embeddingRow.apply_symm_apply (o 0)
    have cj : finSumFinEquiv j = o 1 := finSumFinEquiv.apply_symm_apply (o 1)
    have val := row_at z w D same keys tree v m pass i.1 i.2 j
    change d.embedding (pairCoord (s.embeddingRow i) (finSumFinEquiv j)) = _ at val
    change Coord [s.embeddingRows,s.width] at o
    rw [ri,cj] at val
    have e : pairCoord (o 0) (o 1) = o := pair_eta o
    exact sub_eq_zero.mpr ((congrArg d.embedding e.symm).trans val)
  rw [eq]
  exact entriesVanish_zero l.embeddingCount p.width

end
end AlpogeBuckmaster.Translation.TreeRowNative.Plan
