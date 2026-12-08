import Translation.CellCalculusRecordParams
import Translation.CellBoxReplay

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open Breakdown.CellCert.CellFormula
open private datum_eq relationIndex_eq skeletonRow from Translation.CellCalculusRecordCore
open private member_of_fold from Auxiliary.CellMesh
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

private theorem skeleton_cast (s : RowShift.Layout n) (u v : Tensor (RowShift.Data s))
    (K : Fin n) (ι : ℤ × ℤ) (d : (CellCalculusLayout.layout s u K ι).Datum) :
    (CellCalculusLayout.layout s v K ι).IsSkeletonDatum (Equiv.cast (datum_eq s u v K ι) d) ↔
      (CellCalculusLayout.layout s u K ι).IsSkeletonDatum d := by
  rw [Equiv.cast_apply]
  have eq := cast_heq (datum_eq s u v K ι) d
  simp only [CellLayout.IsSkeletonDatum, CellLayout.Datum, CellCalculusLayout.layout,
    CellCalculusLayout.modeLayout, CellCalculusLayout.mesh, CellMesh.decodeMesh] at eq ⊢
  rw [eq_of_heq eq]

private theorem valid_reindex {L L' : CellLayout} {rows : ℕ} (S : CellParam.Selection L rows)
    (E : L.Datum ≃ L'.Datum) (f : Fin rows → L'.RelIndex)
    (typed : ∀ d, L'.IsSkeletonDatum (E d) ↔ L.IsSkeletonDatum d) :
    let T : CellParam.Selection L' rows := ⟨f,S.solved.trans E.toEmbedding,S.skeleton.map E.toEmbedding⟩
    T.Valid ↔ S.Valid := by
  intro T
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi
      exact h.1 i (Finset.mem_map.mpr ⟨S.solved i,hi,rfl⟩)
    · intro d hd
      exact (typed d).mp (h.2 (E d) (Finset.mem_map.mpr ⟨d,hd,rfl⟩))
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨x,hx,eq⟩ := Finset.mem_map.mp hi
      exact h.1 i (E.injective eq ▸ hx)
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hd
      exact (typed x).mpr (h.2 x hx)

attribute [local irreducible] Layout.rowData

theorem Layout.plan_valid (l : Layout P s k) (w : Tensor P) (K : Fin n)
    (ι : (s.mesh.cells K).resolved) :
    ((l.plan w).selection K ι).Valid ↔ (l.params.selection K ι).Valid := by
  let u := skeletonRow s
  let v := l.rowData w
  let S := l.params.selection K ι
  let eR := relationIndex_eq s u v K ι.val
  let f (i : Fin (l.params.rows K ι)) := cast eR (S.selection i)
  unfold Layout.plan
  dsimp only
  exact valid_reindex
    (L := CellCalculusLayout.layout s u K ι.val) (L' := CellCalculusLayout.layout s v K ι.val)
    S (Equiv.cast (datum_eq s u v K ι.val)) f (skeleton_cast s u v K ι.val)

def ParameterSlices.cellChecks {l : Layout P s k} (v : ParameterSlices l) (K : Fin n)
    (ι : (s.mesh.cells K).resolved) : Region P [] :=
  (CellParam.certificate (l.params.rows K ι) (decide (l.params.selection K ι).Valid)
    (v.values K ι)).conclusion

def ParameterSlices.regions {l : Layout P s k} (v : ParameterSlices l) : List (Region P []) :=
  (List.finRange n).flatMap fun K =>
    (CellBoxReplay.labelList ((s.mesh.cells K).resolved)).map (v.cellChecks K)

/-- Replay every pivot against one tensor. The structural flags depend on the
finite metadata, so the certificate can be formed before reading the walls. -/
def ParameterSlices.certificate {l : Layout P s k} (v : ParameterSlices l) : Certificate P [] where
  premise := ⟨[],.ret .nil⟩
  conclusion := v.regions.foldr Region.inter ⟨[],.ret .nil⟩

theorem ParameterSlices.checked_of_pass {l : Layout P s k}
    (v : ParameterSlices l) (w : Tensor P)
    (pass : v.certificate.conclusion.Mem w .nil)
    (linked : ∀ K ι, ((v.values K ι).eval (.cons w .nil)).get .here =
      CellParam.Selection.blockTensor ((l.plan w).selection K ι)) :
    ParameterChecks l v w := by
  refine ⟨linked,?_⟩
  intro K ι
  have listed : v.cellChecks K ι ∈ v.regions :=
    List.mem_flatMap.mpr ⟨K,List.mem_finRange K,
      List.mem_map.mpr ⟨ι,CellBoxReplay.mem_labelList _ _,rfl⟩⟩
  have hc := member_of_fold v.regions _ w .nil pass _ listed
  have decision : decide ((l.plan w).selection K ι).Valid =
      decide (l.params.selection K ι).Valid := by
    by_cases h : (l.params.selection K ι).Valid
    · simp [h,(l.plan_valid w K ι).mpr h]
    · have hn : ¬ ((l.plan w).selection K ι).Valid := fun q => h ((l.plan_valid w K ι).mp q)
      simp [h,hn]
  rw [decision]
  exact hc

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
