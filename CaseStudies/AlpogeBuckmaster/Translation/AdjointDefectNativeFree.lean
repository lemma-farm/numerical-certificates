import Translation.AdjointDefectNativeLinkedFields
import Translation.AdjointDefectFreeProfiles

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.AdjointDefect Breakdown.CellReduction.Instantiation AdjointDefectEnclosure
open ProfileField FourierReference MeasureTheory
open ShiftEnclosure (vectorTensor)
noncomputable section

attribute [local irreducible] CellMesh.certificate RowFamily.certificate LinkedPotentials.certificate Reduction.certificate

set_option maxHeartbeats 1700000

attribute [local irreducible] entries nativeLinkedWitness LinkedPotentials.reduction DualBounded

private theorem nativeFreeRow_eq
    (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)]) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (j : Fin (parameters s)) :
    let B := entries s a shells offset w
    (LinkedPotentials.reduction s.base.base (nativeLinkedWitness s a w pass).val B).adjointDefect j =
      B.adjointDefect j := by
  intro B
  have rows := nativeLinkedRows (n := n) (width := width) (c := c) (e := e) (m := m) (P := P)
    s a w shells offset pass
  exact congrFun' (α := Fin (parameters s)) (β := AdjointDefectEntry (parameters s)) rows j

theorem nativeAdjointValue_eval
    (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)]) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (j : Fin (parameters s)) (hj : j ∈ (LinkedPotentials.potentialLayout s.base.base).active)
    (q : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) :
    let out := (entries s a shells offset w).adjointDefect j
    (nativeAdjointValue s a j).eval (sampleArgs w q σ y) =
      .cons (vectorTensor (out.field σ y)) .nil := by
  intro out
  let link := nativeLinkedWitness (n := n) (width := width) (c := c) (e := e) (m := m) (P := P) s a w pass
  let B : ReductionEntries (parameters s) := entries s a shells offset w
  let r : AdjointDefectEntry (parameters s) := (LinkedPotentials.reduction s.base.base link.val B).adjointDefect j
  have row : r = out := nativeFreeRow_eq (n := n) (width := width) (c := c) (e := e) (m := m)
    (P := P) s a shells offset w pass j
  have same : PotentialEntry.read (linkedPrefix s a) w = link.val :=
    nativeLinkedWitness_read (n := n) (width := width) (c := c) (e := e) (m := m)
      (P := P) s a w pass
  calc
    _ = .cons (vectorTensor (r.field σ y)) .nil :=
      linkedAdjointValueOnView_eval (n := n) (P := P) s.base.base (linkedPrefix s a) w link same
        B agree j hj q σ y
    _ = _ := congrArg (fun u : AdjointDefectEntry (parameters s) =>
      (Tuple.cons (vectorTensor (u.field σ y)) .nil : Tuple Tensor [Vec 3])) row

theorem nativeTangentValue_eval
    (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)]) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (j i : Fin (parameters s)) (q : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) :
    let out := (entries s a shells offset w).adjointDefect j
    (nativeTangentValue s a i).eval (sampleArgs w q σ y) =
      .cons (vectorTensor (out.free q i σ y)) .nil := by
  intro out
  let link := nativeLinkedWitness (n := n) (width := width) (c := c) (e := e) (m := m) (P := P) s a w pass
  let B : ReductionEntries (parameters s) := entries s a shells offset w
  let r : AdjointDefectEntry (parameters s) := (LinkedPotentials.reduction s.base.base link.val B).adjointDefect j
  have row : r = out := nativeFreeRow_eq (n := n) (width := width) (c := c) (e := e) (m := m)
    (P := P) s a shells offset w pass j
  have same : PotentialEntry.read (linkedPrefix s a) w = link.val :=
    nativeLinkedWitness_read (n := n) (width := width) (c := c) (e := e) (m := m)
      (P := P) s a w pass
  calc
    _ = .cons (vectorTensor (r.free q i σ y)) .nil :=
      linkedTangentValueOnView_eval (n := n) (P := P) s.base.base (linkedPrefix s a) w link same
        B agree j i q σ y
    _ = _ := congrArg (fun u : AdjointDefectEntry (parameters s) =>
      (Tuple.cons (vectorTensor (u.free q i σ y)) .nil : Tuple Tensor [Vec 3])) row

private theorem tangentDifferentiable_congr (F G : ℝ → Space → Space) (h : F = G) :
    (∀ᵐ y : Space ∂volume, ∀ σ : ℝ, DifferentiableAt ℝ (F σ) y) →
      ∀ᵐ y : Space ∂volume, ∀ σ : ℝ, DifferentiableAt ℝ (G σ) y := by
  subst G
  exact id

theorem nativeTangent_ae_differentiable
    (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)]) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (symmetry : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness) (Q : Tensor (Vec c.parameters)),
      ConjugateKeys (ProfileField.movedShapeParams c rs v.val Q) (ProfileField.givenJets c rs v.val).model ∧
      FlipKeys (ProfileField.movedShapeParams c rs v.val Q) (ProfileField.givenJets c rs v.val).model)
    (j i : Fin (parameters s)) (q : Fin (parameters s) → ℝ) :
    let out := (entries s a shells offset w).adjointDefect j
    ∀ᵐ y : Space ∂volume, ∀ σ : ℝ, DifferentiableAt ℝ (out.free q i σ) y := by
  intro out
  let link := nativeLinkedWitness (n := n) (width := width) (c := c) (e := e) (m := m) (P := P) s a w pass
  let B : ReductionEntries (parameters s) := entries s a shells offset w
  let r : AdjointDefectEntry (parameters s) := (LinkedPotentials.reduction s.base.base link.val B).adjointDefect j
  have row : r = out := nativeFreeRow_eq (n := n) (width := width) (c := c) (e := e) (m := m)
    (P := P) s a shells offset w pass j
  exact tangentDifferentiable_congr (r.free q i) (out.free q i)
    (congrArg (fun u : AdjointDefectEntry (parameters s) => u.free q i) row)
    (linkedTangent_ae_differentiable (n := n) s.base.base link B symmetry j i q)


/-- Each free dual field is bounded by the corresponding coefficient in the
same scalar table used by the diagonal free budget. -/
theorem native_free_dual_of_checks
    (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (j i : Fin (parameters s)) (hj : j ∈ (LinkedPotentials.potentialLayout s.base.base).active)
    (layout : EnergyLayout P profiles (parameters s)) (capSlot : layout.bound = AdjointDefectScalars.freeDualCap a.adjointDefects j i)
    (w : (energyCertificate layout).witness)
    (pass : IncludedAt (a.data w.val) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (symmetry : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness) (Q : Tensor (Vec c.parameters)),
      ConjugateKeys (ProfileField.movedShapeParams c rs v.val Q) (ProfileField.givenJets c rs v.val).model ∧
      FlipKeys (ProfileField.movedShapeParams c rs v.val Q) (ProfileField.givenJets c rs v.val).model)
    (q : Fin (parameters s) → ℝ)
    (origin : vectorEntry (PotentialEntry.read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < profiles+1, vectorEntry (PotentialEntry.read layout.knots w.val) i <
      vectorEntry (PotentialEntry.read layout.knots w.val) (i+1))
    (secants : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      0 < ((radialSecantMargin layout (nativeFreeSecant s a j i)).eval
        (radialSecantTestArgs w.val q σ y h ε)).get .here (fun i => Fin.elim0 i)) :
    let r := (entries s a shells offset w.val).adjointDefect j
    DualBounded (fun σ y => transposeApply (fderiv ℝ (r.free q i σ) y) (r.field σ y))
      (AdjointDefectScalars.dualBound a.adjointDefects w.val j i) := by
  intro r
  have hc : 2 * cap layout w.val = AdjointDefectScalars.dualBound a.adjointDefects w.val j i := by
    change 2 * ((layout.bound.eval (.cons w.val .nil)).get .here (fun i => Fin.elim0 i)) = _
    rw [capSlot, AdjointDefectScalars.freeDualCap_eval]
    change 2 * (AdjointDefectScalars.dualBound a.adjointDefects w.val j i / 2) = _
    ring
  rw [← hc]
  apply free_dual_of_radial_checks layout w q (nativeTangentValue s a i) (nativeAdjointValue s a j)
    (r.free q i) r.field _ _ _ origin ordered secants
  · exact nativeTangentValue_eval s a shells offset w.val pass agree j i q
  · exact nativeAdjointValue_eval s a shells offset w.val pass agree j hj q
  · exact nativeTangent_ae_differentiable s a shells offset w.val pass symmetry j i q

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
