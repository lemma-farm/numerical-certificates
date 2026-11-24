import Translation.TreeRowNative
import Translation.TreeRowNativeResidual
import Auxiliary.TreeRowReasonNormalRanks
import Translation.TreeRowReasonNormalIndices
import Translation.TreeRowConditionsConjugate
import Translation.TreeRowConditionsReasons

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Assembly
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidate.Program
open TreeRowReason (EvaluationChoice EvaluationChecks PlaneChecks TileJoinChecks tileJoin_eval
  rankResiduals RankChecks AvailableBefore)
open private rankArgs from Auxiliary.TreeRowReasonNormalRanks
open private layout_eq from Translation.TreeRowNative
open Breakdown.CellCert.CellCoordinates (SkeletonKey keyOf)
noncomputable section

variable {n k : ℕ} {P Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

private def frameScale (a : Fin 3) : ℤ := if a = 0 then 1 else -1

def reflectionScale : SkeletonKey → ℤ
  | .velocity _ _ _ _ _ _ a _ | .corner _ _ a => frameScale a
  | .gradient _ _ _ _ _ _ a _ => -frameScale a
  | .pressure .. => 1
  | .stream _ => -1
  | .private_ => 0

theorem reflectionScale_eq (key : SkeletonKey) :
    (reflectionScale key : ℝ) = keyFlipSign key := by
  have frame (a : Fin 3) : (frameScale a : ℝ) = Breakdown.CertCell.frameSign a := by
    by_cases h : a = 0 <;> simp [frameScale, Breakdown.CertCell.frameSign, h]
  cases key <;> simp [reflectionScale, keyFlipSign, frame, Breakdown.CertCell.frameSign]

theorem evaluationChecks (choice : EvaluationChoice) (ι : ℤ × ℤ) (key : SkeletonKey)
    (plane : match choice with
      | .direct | .conjugate => True
      | .reflected | .reflectedConjugate => PlaneChecks key) :
    EvaluationChecks choice ι key (choice.decode ι key) := by
  cases choice <;> refine ⟨by simp, by simp, ?_, plane⟩ <;>
    intro ε hp <;> simpa [tileJoin_eval] using hp

private def nativeKey (K : Fin n) (a : NativeVar shift K) : SkeletonKey :=
  keyOf (CellCalculusLayout.layout shift (fun _ => 0) K a.1.1) a.2

def evaluationCode (K : Fin n) (a : NativeVar shift K) : EvaluationChoice → Bool × ℤ
  | .direct => (false,1)
  | .conjugate => (true,1)
  | .reflected => (false,reflectionScale (nativeKey K a))
  | .reflectedConjugate => (true,reflectionScale (nativeKey K a))

private def Code.partExpectation {K : Fin n} {a : NativeVar shift K}
    (c : Code p K a) (P : TensorTy) : Option (Values P (CMat 1 p.slaved)) :=
  match c with
  | .key choice parts =>
    let eval := evaluationCode K a choice
    some (partRow P p.slaved eval.1 parts.1 parts.2 eval.2)
  | .leaf conj _ parts => some (partRow P p.slaved conj parts.1 parts.2)
  | .unused => some (partRow P p.slaved false none none)
  | _ => none

private def Plan.partChecksAt (z : Plan p) (tree : Values P p.Data) (K : Fin n) (a : NativeVar shift K) :
    List (Region P (Tests p.width)) :=
  ((z.reason K a).partExpectation P).toList.map (compareRow (packedRow p tree K a))

private def Plan.partChecks (z : Plan p) (tree : Values P p.Data) : List (Region P (Tests p.width)) :=
  (List.finRange n).flatMap fun K =>
    (Finset.univ : Finset (NativeVar shift K)).toList.flatMap (z.partChecksAt tree K)

/-- The key, leaf, and unused vectors that are prescribed by discrete part addresses. -/
def Plan.partCertificate (z : Plan p) (tree : Values P p.Data) : Certificate P (Tests p.width) :=
  certificate (z.partChecks tree)

private theorem partRows_of_witness (z : Plan p) (tree : Values P p.Data)
    (v : (z.partCertificate tree).witness) (K : Fin n) (a : NativeVar shift K)
    (m : Values P (CMat 1 p.slaved)) (target : (z.reason K a).partExpectation P = some m)
    (j : Fin p.slaved) :
    read (packedRow p tree K a) v.val (pairCoord (0 : Fin 1) j) =
      read m v.val (pairCoord (0 : Fin 1) j) := by
  have member : compareRow (width := p.width) (packedRow p tree K a) m ∈ z.partChecks tree := by
    unfold Plan.partChecks
    refine List.mem_flatMap.mpr ⟨K,List.mem_finRange K,?_⟩
    refine List.mem_flatMap.mpr ⟨a,Finset.mem_toList.mpr (Finset.mem_univ a),?_⟩
    simp [Plan.partChecksAt, target]
  exact compareRow_at _ _ v.val (fun ε hp => witness_mem _ v _ member _ ε hp) j

theorem Plan.leafVector_of_witness (z : Plan p) (tree : Values P p.Data)
    (v : (z.partCertificate tree).witness) (K : Fin n) (a source : NativeVar shift K)
    (conj : Bool) (parts : Parts p.slaved) (tag : z.reason K a = .leaf conj source parts)
    (j : Fin p.slaved) :
    read (packedRow p tree K a) v.val (pairCoord (0 : Fin 1) j) = partVec parts.1 parts.2 conj j := by
  rw [← partRow_at v.val conj parts.1 parts.2 j]
  exact partRows_of_witness z tree v K a _ (by simp [tag, Code.partExpectation]) j

theorem Plan.unusedVector_of_witness (z : Plan p) (tree : Values P p.Data)
    (v : (z.partCertificate tree).witness) (K : Fin n) (a : NativeVar shift K)
    (tag : z.reason K a = .unused) (j : Fin p.slaved) :
    read (packedRow p tree K a) v.val (pairCoord (0 : Fin 1) j) = 0 := by
  have eq := partRows_of_witness z tree v K a (partRow P p.slaved false none none)
    (by simp [tag, Code.partExpectation]) j
  simpa [partRow_at, partVec] using eq

theorem Plan.keyVector_of_witness (z : Plan p) (tree : Values P p.Data)
    (v : (z.partCertificate tree).witness) (K : Fin n) (a : NativeVar shift K)
    (conj : Bool) (parts : Parts p.slaved)
    (tag : z.reason K a = .key (if conj then .conjugate else .direct) parts) (j : Fin p.slaved) :
    read (packedRow p tree K a) v.val (pairCoord (0 : Fin 1) j) = partVec parts.1 parts.2 conj j := by
  rw [← partRow_at v.val conj parts.1 parts.2 j]
  exact partRows_of_witness z tree v K a _ (by cases conj <;> simp [tag, Code.partExpectation, evaluationCode]) j

theorem Plan.selectedKeyVector_of_witness (z : Plan p) (tree : Values P p.Data)
    (v : (z.partCertificate tree).witness) (K : Fin n) (a : NativeVar shift K)
    (choice : EvaluationChoice) (parts : Parts p.slaved) (tag : z.reason K a = .key choice parts)
    (j : Fin p.slaved) :
    let eval := evaluationCode K a choice
    read (packedRow p tree K a) v.val (pairCoord (0 : Fin 1) j) =
      (eval.2 : ℂ) * partVec parts.1 parts.2 eval.1 j := by
  dsimp only
  rw [← scaledPartRow_at v.val (evaluationCode K a choice).1 parts.1 parts.2
    (evaluationCode K a choice).2 j]
  exact partRows_of_witness z tree v K a _ (by simp [tag, Code.partExpectation]) j

private def rankScalar (P : TensorTy) (j : ℕ) : Values P ⟨.int,[]⟩ :=
  tensorMap [_w] =>
    letTensor target : ⟨.int,[]⟩ := ∑ᵀ over [] => Expr.integer j;
    yieldTensors [target]

private theorem rankScalar_read (v : Tensor P) (j : ℕ) :
    read (rankScalar P j) v = fun _ => (j : ℤ) := by
  funext o
  change (j : ℤ) + 0 = j
  simp

private def activeFlag (b : Bool) : ℤ := if b then 1 else 0

/-- Check rank and availability at fixed native source and target addresses. -/
def Plan.availabilityRegion {count : ℕ} (z : Plan p) (tree : Values P p.Data) (K : Fin n)
    (target : NativeVar shift K) (source : Fin count → NativeVar shift K) : Region P (Tests p.width) :=
  let rank := tree.pipeMaps (TreeCandidate.Packed.intVector fun j => (z.rank K (source j) : ℤ))
  let active := tree.pipeMaps (TreeCandidate.Packed.intVector fun j => activeFlag (z.reason K (source j)).active)
  fromKernel (ss := [[count],[count]]) (static (collect (.cons rank (.cons active
    (.cons (rankScalar P (z.rank K target)) .nil))))) (rankResiduals count)

set_option maxHeartbeats 350000 in
theorem Plan.availability_of_mem {count : ℕ} (z : Plan p) (tree : Values P p.Data) (K : Fin n)
    (target : NativeVar shift K) (source : Fin count → NativeVar shift K) (v : Tensor P)
    (pass : (z.availabilityRegion tree K target source).Mem v (tests (fun _ => 0) 1))
    (j : Fin count) : z.rank K (source j) < z.rank K target ∧ (z.reason K (source j)).active = true := by
  rw [Plan.availabilityRegion, kernel_mem, static_eval] at pass
  simp only [collect_cons_eval, collect_nil_eval, read_pipeMaps, rankScalar_read] at pass
  have hRank (f : Fin count → ℤ) : read (TreeCandidate.Packed.intVector f) (read tree v) =
      fun o => f (o 0) := TreeCandidate.Packed.intVector_read f _
  rw [hRank, hRank] at pass
  have h : RankChecks (fun o => (z.rank K (source (o 0)) : ℤ))
      (fun o => activeFlag (z.reason K (source (o 0))).active) (z.rank K target : ℤ) := by
    intro i
    exact ⟨pass.1 (vecCoord i), pass.2.1 (vecCoord i)⟩
  obtain ⟨earlier, active⟩ := h.at j
  refine ⟨by exact_mod_cast earlier,?_⟩
  change 0 < activeFlag (z.reason K (source j)).active at active
  cases eq : (z.reason K (source j)).active <;> simp_all [activeFlag]

/-- A native rank result applies to the same paper rows after decoding. -/
theorem Plan.availableBefore (z : Plan p) (w : Tensor Q) (v : Tensor P) (m : Sources z P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues)
    (d : TreeCandidate.Tables (p.realize w D same keys)) (K : Fin D.mesh.count)
    (target source : PaperVar l w D same K)
    (earlier : z.rank (nativeCell l w D same K) (datumEquiv l w D same K source) <
      z.rank (nativeCell l w D same K) (datumEquiv l w D same K target))
    (active : (z.reason (nativeCell l w D same K) (datumEquiv l w D same K source)).active = true) :
    AvailableBefore (TreeRowConditions.decodeRows _ d (z.decode w D same m v keys d)) K target source := by
  refine ⟨earlier,?_⟩
  exact (Code.decode_active _ _ _ _ _ _ _ _).2 active

/-- A leaf's two resolved labels use the same geometric data of their native cell. -/
theorem conjugateGeometry (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (ι ι' : ℤ × ℤ) :
    TreeRowConditions.ConjugateGeometry (((l.decodeWithPins w D same).layouts K).layout ι)
      (((l.decodeWithPins w D same).layouts K).layout ι') := by
  rw [layout_eq l w D same K ι, layout_eq l w D same K ι']
  unfold CellCalculusLayout.layout
  exact TreeRowConditions.conjugateGeometry_of_layouts _ _ _ _ _ _ ι ι'

/-- An exact equality from the native vector residual discharges the paper row-vector check. -/
theorem vectorPasses_of_equal {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
    {T : TreeEntry D R} (W : RowEntry D R T) (K : Fin D.mesh.count)
    (a : CellCalculus.CellVar D.mesh K (R.layouts K)) (target : T.Slaved → ℂ)
    (h : W.rowVec K a = target) : TreeRowConditions.VectorPasses W K a target := by
  let _ : Fintype T.Slaved := T.slavedFintype
  simpa only [TreeRowConditions.VectorPasses, h, sub_self] using entriesVanish_zero (Fintype.card T.Slaved) 1

end
end AlpogeBuckmaster.Translation.TreeRowNative
