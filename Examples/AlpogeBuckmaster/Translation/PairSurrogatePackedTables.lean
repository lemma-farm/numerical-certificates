import Translation.PairSurrogatePackedChecks
import Translation.PairSurrogateNativeMoments
import Translation.PairSurrogateRecord

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode AssemblyGamma CellCalculusRecord TensorMap
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {l : FiniteLayout P s k}

abbrev localIndex (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) : Fin n := K.cast (congrArg CellMesh.count same).symm

theorem mesh_box_at {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    M.box (K.cast (congrArg CellMesh.count same).symm) = N.box K := by
  subst M
  rfl

private theorem Fields.slack_at {M : CellMesh} (B : CellCalculusRecord.Fields k M)
    (D : CellLayerData k C nE nM) (same : M = D.mesh) (K : Fin D.mesh.count) :
    let j := K.cast (congrArg CellMesh.count same).symm
    let R := B.toPaper D same
    R.pairSlackLabels K = B.pairSlackLabels j ∧
      R.pairSlackWeight K = B.pairSlackWeight j ∧ R.kappaCost K = B.kappaCost j := by
  subst M
  exact ⟨rfl,rfl,rfl⟩

theorem slack_at (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) :
    let j := localIndex w D same K
    let R := l.decodeWithPins w D same
    let B := l.pairSlack w
    R.pairSlackLabels K = B.labelsAt j ∧ R.pairSlackWeight K = B.weightAt j ∧ R.kappaCost K = B.kappaAt j :=
  Fields.slack_at (l.fields w D same) (l.withCharges w D same) same K

/-- Each actual slack label has the unique address specified by the cell layout. -/
def slackEquiv (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) :
    Fin (l.slackCount (localIndex w D same K)) ≃ (l.decodeWithPins w D same).pairSlackLabels K := by
  let B := l.pairSlack w
  let c := localIndex w D same K
  let Q := l.decodeWithPins w D same
  let f (j : Fin (l.slackCount c)) : Q.pairSlackLabels K :=
    ⟨B.labelAt c j, by rw [(slack_at w D same K).1]; exact (B.mem_labelsAt c _).2 ⟨j,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    have eq := congrArg (fun u : Q.pairSlackLabels K => u.val) h
    exact (B.labelAt c).injective eq
  · intro ι
    have mem := Eq.mp (congrArg (fun S : Finset Label => ι.val ∈ S)
      (slack_at w D same K).1) ι.2
    obtain ⟨j,hj⟩ := (B.mem_labelsAt c ι.1).1 mem
    exact ⟨j,Subtype.ext hj⟩

@[simp] theorem slackEquiv_val (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (i : Fin (l.slackCount (localIndex w D same K))) :
    (slackEquiv w D same K i).1 = (l.pairSlack w).labelAt (localIndex w D same K) i := rfl

def PackedLayout.tables (a : PackedLayout l) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) : ErrorTables (l.decodeWithPins w D same) a.errorDegree where
  cap o := scalar (a.cap (localIndex w D same (o 0))) w
  envelope K u :=
    let ι := (Fintype.equivFin ((l.decodeWithPins w D same).pairSlackLabels K)).symm (u 0)
    let j := (slackEquiv w D same K).symm ι
    read (Q := PolynomialCoefficients 1 a.errorDegree)
      (a.envelope (localIndex w D same K) j (u 1)) w (coefficientCoord (0 : Fin 1) (u 2) (u 3))

@[simp] theorem PackedLayout.errorCap_eq (a : PackedLayout l) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) :
    (a.tables w D same).errorCap K = scalar (a.cap (localIndex w D same K)) w := rfl

theorem PackedLayout.polynomial_eq (a : PackedLayout l) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (j : Fin (l.slackCount (localIndex w D same K))) (i : Fin k) :
    (a.tables w D same).polynomial K (slackEquiv w D same K j) i =
      physical (d := a.errorDegree) (fun r z =>
        read (a.envelope (localIndex w D same K) j i) w (coefficientCoord 0 r z)) := by
  unfold ErrorTables.polynomial PackedLayout.tables
  apply congrArg (physical (d := a.errorDegree))
  funext r z
  let J := slackEquiv w D same K
  let E := Fintype.equivFin ((l.decodeWithPins w D same).pairSlackLabels K)
  change read (a.envelope (localIndex w D same K) (J.symm (E.symm (E (J j)))) i)
    w (coefficientCoord (0 : Fin 1) r z) = _
  rw [E.symm_apply_apply, J.symm_apply_apply]

theorem PackedLayout.errorMoment_eq (a : PackedLayout l) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (valid : IsCellBox (D.mesh.box K))
    (j : Fin (l.slackCount (localIndex w D same K))) (i : Fin k) :
    scalar (a.errorMoment (localIndex w D same K) j i) w =
      envelopeMoment (D.mesh.box K) ((a.tables w D same).polynomial K (slackEquiv w D same K j) i) := by
  rw [a.polynomial_eq w D same]
  let K' := localIndex w D same K
  let x := read (a.envelope K' j i) w
  let endpoints (box : CellBox) : Tuple Tensor [R0,R0,R0,R0] :=
    .cons (fun _ => box.r₁) (.cons (fun _ => box.r₂) (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil)))
  have hes : (l.toLayout.endpoints K').eval (.cons w .nil) = endpoints (D.mesh.box K) :=
    (l.toLayout.endpoints_eq w K').trans (congrArg endpoints (mesh_box_at same K))
  have replay : (a.errorMoment K' j i).eval (.cons w .nil) =
      (envelopeIntegral a.errorDegree).eval (momentArguments x (D.mesh.box K)) := by
    rw [PackedLayout.errorMoment, pipeMaps_eval, pairMaps_eval, read_eval, hes]
    rfl
  exact congrArg (fun res : Tuple Tensor [R0] => res.get .here (fun v => Fin.elim0 v))
    (replay.trans (envelopeIntegral_eval x _ valid))

private theorem sum_finRange {A : Type*} [AddCommMonoid A] (f : Fin n → A) :
    ((List.finRange n).map f).sum = ∑ j, f j := by
  simp only [List.finRange, List.map_ofFn, Function.comp_apply, List.sum_ofFn]

theorem PackedLayout.weight_eq (a : PackedLayout l) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (j : Fin (l.slackCount (localIndex w D same K))) :
    scalar (a.weight (localIndex w D same K) j) w =
      (l.decodeWithPins w D same).pairSlackWeight K (slackEquiv w D same K j).1 := by
  rw [(slack_at w D same K).2.1, slackEquiv_val]
  exact (scalar_vector_entry _ _ _).trans
    ((l.pairSlack w).weightAt_label (localIndex w D same K) j).symm

theorem PackedLayout.kappa_eq (a : PackedLayout l) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) :
    scalar (a.localKappa (localIndex w D same K)) w = (l.decodeWithPins w D same).kappaCost K := by
  rw [(slack_at w D same K).2.2]
  exact scalar_vector_entry _ _ _

theorem PackedLayout.cost_eq (a : PackedLayout l) (w : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (valid : IsCellBox (D.mesh.box K)) :
    scalar (a.cost (localIndex w D same K)) w = (a.tables w D same).charge K := by
  unfold PackedLayout.cost ErrorTables.charge
  rw [scalar_total, List.map_map, sum_finRange, ← (slackEquiv w D same K).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply, scalar_divideCost, a.weight_eq w D same K]
  congr 1
  rw [scalar_total, List.map_map, sum_finRange]
  exact Finset.sum_congr rfl fun i _ => a.errorMoment_eq w D same K valid j i

theorem PackedLayout.budget_checks (a : PackedLayout l) (D : CellLayerData k C nE nM)
    (w : (a.certificate D.azimuthOrder).witness) (same : l.toLayout.mesh w.val = D.mesh)
    (valid : IsCellMesh D.mesh) :
    (a.tables w.val D same).BudgetChecks (scalar a.global w.val) := by
  constructor
  · intro K
    apply weakTable_one _ (sub_nonneg.mpr ?_)
    exact le_trans (a.cost_eq w.val D same K (valid.box_valid K)).symm.le
      ((a.cellCap w _).trans_eq (a.errorCap_eq w.val D same K).symm)
  · apply weakTable_one _ (sub_nonneg.mpr ?_)
    have h := a.globalCap w
    unfold PackedLayout.totalCost at h
    simp only [scalar_total, List.map_append, List.sum_append, List.map_map, sum_finRange,
      Function.comp_apply] at h
    let eq : Fin D.mesh.count ≃ Fin n := finCongr (congrArg CellMesh.count same).symm
    refine le_trans (le_of_eq ?_) h
    change (∑ K : Fin D.mesh.count, (l.decodeWithPins w.val D same).kappaCost K) +
      (∑ K : Fin D.mesh.count, (a.tables w.val D same).errorCap K) = _
    congr 1
    · calc
        _ = ∑ K : Fin D.mesh.count, scalar (a.localKappa (eq K)) w.val :=
          Finset.sum_congr rfl fun K _ => (a.kappa_eq w.val D same K).symm
        _ = _ := eq.sum_comp (fun K => scalar (a.localKappa K) w.val)
    · calc
        _ = ∑ K : Fin D.mesh.count, scalar (a.cap (eq K)) w.val :=
          Finset.sum_congr rfl fun K _ => a.errorCap_eq w.val D same K
        _ = _ := eq.sum_comp (fun K => scalar (a.cap K) w.val)

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
