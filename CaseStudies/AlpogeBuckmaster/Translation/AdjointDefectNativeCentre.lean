import Translation.AdjointDefectNativeLinkedFields
import Translation.AdjointDefectNativePrograms

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.AdjointDefect Breakdown.CellReduction.Instantiation AdjointDefectEnclosure
open FourierReference MeasureTheory

open scoped Topology
noncomputable section

attribute [local irreducible] CellMesh.certificate RowFamily.certificate LinkedPotentials.certificate Reduction.certificate

set_option maxHeartbeats 1600000

private theorem nativeCentreWeight
    (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (b : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ))
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion) :
    ShiftEnclosure.packedEntry
      (InstantiationCandidate.shiftTable s.base.base.base (ReductionCandidate.core s.base.base.base
        (LinkedPotentials.baseData s.base.base (nativeLinkedWitness s a w pass).val)))
      0 ScalarField.weight.column = (decodePacked s a shells b w reps).cert.weight := rfl

private def nativeCentreTarget (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (b : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (j : Fin (parameters s)) (q : Fin (parameters s) → ℝ) :
    ℝ → Space → Space :=
  let d := (decodePacked s a shells b w reps).cert
  let r := (entries s a shells b w).adjointDefect j
  remainderField d.weight (r.centreResidual q) r.pinFlux r.centrePotential

attribute [local irreducible] decodePacked entries nativeLinkedWitness LinkedPotentials.reduction remainderField
  ProfileField.certificate LinkedPotentials.baseData InstantiationCandidate.shiftTable
  Sources.data linkedPrefix

private theorem nativeCentreRow_eq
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

theorem nativeCentreTarget_eq
    (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (b : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (j : Fin (parameters s)) (q : Fin (parameters s) → ℝ) :
    let d := (decodePacked s a shells b w reps).cert
    let r := (entries s a shells b w).adjointDefect j
    remainderField d.weight (r.centreResidual q) r.pinFlux r.centrePotential =
      nativeCentreTarget s a shells b w reps j q := rfl

attribute [local irreducible] nativeCentreTarget

/-- The native centre secants converge to the remainder of the decoded row. -/
theorem nativeCentre_ae_tendsto
    (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (b : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ))
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (symmetry : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness) (Q : Tensor (Vec c.parameters)),
      ConjugateKeys (ProfileField.movedShapeParams c rs v.val Q) (ProfileField.givenJets c rs v.val).model ∧
      FlipKeys (ProfileField.movedShapeParams c rs v.val Q) (ProfileField.givenJets c rs v.val).model)
    (j : Fin (parameters s)) (hj : j ∈ (LinkedPotentials.potentialLayout s.base.base).active)
    (q : Fin (parameters s) → ℝ) :
    ∀ᵐ y : Space ∂volume, ∀ σ : ℝ, Filter.Tendsto
      (radialSecantSample (nativeCentreSecant s a j) w q σ y) (𝓝[>] (0 : ℝ))
      (𝓝 (nativeCentreTarget s a shells b w reps j q σ y)) := by
  rw [← nativeCentreTarget_eq s a shells b w reps j q]
  let link := nativeLinkedWitness (n := n) (width := width) (c := c) (e := e) (m := m)
    (P := P) s a w pass
  have same : PotentialEntry.read (linkedPrefix s a) w = link.val :=
    nativeLinkedWitness_read (n := n) (width := width) (c := c) (e := e) (m := m)
      (P := P) s a w pass
  let B := entries s a shells b w
  let r := (LinkedPotentials.reduction s.base.base link.val B).adjointDefect j
  let wgt := ShiftEnclosure.packedEntry (InstantiationCandidate.shiftTable s.base.base.base
    (ReductionCandidate.core s.base.base.base (LinkedPotentials.baseData s.base.base link.val))) 0 ScalarField.weight.column
  have h : ∀ᵐ y : Space ∂volume, ∀ σ : ℝ, Filter.Tendsto
      (radialSecantSample (P := P) (k := parameters s)
        (secantOnView (P := P) (A := LinkedPotentials.Data s.base.base) (k := parameters s)
          (linkedPrefix s a) (linkedCentreSecant s.base.base j)) w q σ y) (𝓝[>] (0 : ℝ))
      (𝓝 (remainderField wgt (r.centreResidual q) r.pinFlux r.centrePotential σ y)) :=
    linkedCentreOnView_ae_tendsto (n := n) (P := P) s.base.base (linkedPrefix s a) w link same
      B agree symmetry j hj q
  have rows : r = B.adjointDefect j := nativeCentreRow_eq (n := n) (width := width) (c := c)
    (e := e) (m := m) (P := P) s a shells b w pass j
  have weight : wgt = (decodePacked s a shells b w reps).cert.weight :=
    nativeCentreWeight (n := n) (width := width) (c := c) (e := e) (m := m) (P := P) s a shells b w reps pass
  rw [rows, weight] at h
  rw [show nativeCentreSecant s a j =
    secantOnView (P := P) (A := LinkedPotentials.Data s.base.base) (k := parameters s)
      (linkedPrefix s a) (linkedCentreSecant s.base.base j) from rfl]
  exact h

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
