import Translation.AdjointDefectNativePrograms
import Translation.AdjointDefectCentreLinked
import Translation.AdjointDefectTangentAE

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.AdjointDefect Breakdown.CellReduction.Instantiation AdjointDefectEnclosure
open ProfileField FourierReference MeasureTheory
open ShiftEnclosure (vectorTensor packedEntry)
open private energySampleView_eval from Translation.AdjointDefectEnergyView
open private linkedBase linkedAdjoint linkedAdjointWitness linkedAdjointWitness_eq
  linkedFamilyWitness linkedFamilyWitness_eq dataView dataView_sample_eval from Translation.AdjointDefectCentreLinkedData
open scoped Topology
noncomputable section

set_option maxHeartbeats 1400000

attribute [local irreducible] CellMesh.certificate RowFamily.certificate LinkedPotentials.certificate

private theorem linkedAdjointValue_eval (ls : LinkedPotentials.Layout n)
    (link : (LinkedPotentials.certificate ls).witness) (B : ReductionEntries (LinkedPotentials.parameters ls))
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (j : Fin (LinkedPotentials.parameters ls)) (hj : j ∈ (LinkedPotentials.potentialLayout ls).active)
    (q : Fin (LinkedPotentials.parameters ls) → ℝ) (σ : ℝ) (y : Space) :
    ((dataView (linkedAdjoint ls)).pipeMaps (adjointValue (OffsetEnclosure.adjointLayout ls.base) j)).eval
        (sampleArgs link.val q σ y) =
      .cons (vectorTensor (((LinkedPotentials.reduction ls link.val B).adjointDefect j).field σ y)) .nil := by
  let w := linkedAdjointWitness ls link
  let chart := OffsetEnclosure.adjointLayout ls.base
  let f := adjointValue chart j
  let v := AdjointShape.fieldWitness chart w j hj
  calc
    _ = f.eval (sampleArgs (PotentialEntry.read (linkedAdjoint ls) link.val) q σ y) :=
      dataView_sample_eval (linkedAdjoint ls) f link.val q σ y
    _ = f.eval (sampleArgs w.val q σ y) :=
      congrArg (fun data => f.eval (sampleArgs data q σ y)) (linkedAdjointWitness_eq ls link).symm
    _ = _ := adjointValue_eval chart w.val j (agree _ _ v) q σ y

private theorem linkedTangentValue_eval (ls : LinkedPotentials.Layout n)
    (link : (LinkedPotentials.certificate ls).witness) (B : ReductionEntries (LinkedPotentials.parameters ls))
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (j i : Fin (LinkedPotentials.parameters ls)) (q : Fin (LinkedPotentials.parameters ls) → ℝ)
    (σ : ℝ) (y : Space) :
    let tc := OffsetEnclosure.shiftLayout ls.base
    let p := (linkedBase ls).pipeMaps (OffsetEnclosure.familyInput ls.base)
    ((dataView p).pipeMaps (movedTangentValue tc.chart tc.centre tc.tangents (i.cast tc.arity.symm))).eval
        (sampleArgs link.val q σ y) =
      .cons (vectorTensor (((LinkedPotentials.reduction ls link.val B).adjointDefect j).free q i σ y)) .nil := by
  intro tc p
  let fw := linkedFamilyWitness ls link
  let u := i.cast tc.arity.symm
  let f := movedTangentValue tc.chart tc.centre tc.tangents u
  let v := tangentWitness tc.chart tc.centre tc.tangents tc.arity fw u
  calc
    _ = f.eval (sampleArgs (PotentialEntry.read p link.val) q σ y) :=
      dataView_sample_eval p f link.val q σ y
    _ = f.eval (sampleArgs fw.val q σ y) :=
      congrArg (fun data => f.eval (sampleArgs data q σ y)) (linkedFamilyWitness_eq ls link).symm
    _ = _ := movedTangentValue_eval tc.chart tc.centre tc.tangents tc.arity fw.val u (agree _ _ v) q σ y

theorem linkedTangent_ae_differentiable (ls : LinkedPotentials.Layout n)
    (link : (LinkedPotentials.certificate ls).witness) (B : ReductionEntries (LinkedPotentials.parameters ls))
    (symmetry : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness) (Q : Tensor (Vec c.parameters)),
      ConjugateKeys (ProfileField.movedShapeParams c rs v.val Q) (ProfileField.givenJets c rs v.val).model ∧
      FlipKeys (ProfileField.movedShapeParams c rs v.val Q) (ProfileField.givenJets c rs v.val).model)
    (j i : Fin (LinkedPotentials.parameters ls)) (q : Fin (LinkedPotentials.parameters ls) → ℝ) :
    ∀ᵐ y : Space ∂volume, ∀ σ : ℝ, DifferentiableAt ℝ
      (((LinkedPotentials.reduction ls link.val B).adjointDefect j).free q i σ) y := by
  let tc := OffsetEnclosure.shiftLayout ls.base
  let fw := linkedFamilyWitness ls link
  let u := i.cast tc.arity.symm
  let v := tangentWitness tc.chart tc.centre tc.tangents tc.arity fw u
  let Q : Tensor (Vec tc.chart.parameters) := fun x => q (x 0)
  have sym := symmetry _ _ v Q
  exact movedTangent_ae_differentiable tc.chart tc.centre tc.tangents tc.arity fw u q sym.1 sym.2

private theorem pullSecantLimit (view : TensorMap [P] [A])
    (program : TensorMap (ParameterSecantQuery A k) [Vec 3]) (w : Tensor P)
    (q : Fin k → ℝ) (v : Tensor A) (same : PotentialEntry.read view w = v)
    (F G : ℝ → Space → Space) (target : F = G)
    (h : ∀ᵐ y : Space ∂volume, ∀ σ : ℝ,
      Filter.Tendsto (radialSecantSample program v q σ y) (𝓝[>] (0 : ℝ)) (𝓝 (F σ y))) :
    ∀ᵐ y : Space ∂volume, ∀ σ : ℝ,
      Filter.Tendsto (radialSecantSample (secantOnView view program) w q σ y) (𝓝[>] (0 : ℝ)) (𝓝 (G σ y)) := by
  filter_upwards [h] with y hy σ
  have p : radialSecantSample (secantOnView view program) w q σ y =
      radialSecantSample program v q σ y := by
    funext h
    exact (radialSecantSample_onView view program w q σ y h).trans
      (congrArg (fun u => radialSecantSample program u q σ y h) same)
  rw [p, ← target]
  exact hy σ


private theorem viewPoint_eval (ls : LinkedPotentials.Layout n) (view : TensorMap [P] [LinkedPotentials.Data ls])
    (w : Tensor P) (u : Tensor (LinkedPotentials.Data ls)) (same : PotentialEntry.read view w = u)
    (q : Fin (LinkedPotentials.parameters ls) → ℝ) (σ : ℝ) (y : Space) :
    (energySampleView view (LinkedPotentials.parameters ls)).eval (sampleArgs w q σ y) =
      sampleArgs u q σ y :=
  (energySampleView_eval _ _ _).trans (congrArg (fun data => sampleArgs data q σ y) same)

/-- The fixed adjoint value in any parent tensor with the same linked field
coefficients and an exact projection to a checked field block. -/
theorem linkedAdjointValueOnView_eval (ls : LinkedPotentials.Layout n)
    (view : TensorMap [P] [LinkedPotentials.Data ls]) (w : Tensor P)
    (link : (LinkedPotentials.certificate ls).witness) (same : PotentialEntry.read view w = link.val)
    (B : ReductionEntries (LinkedPotentials.parameters ls))
    (agree : ∀ (c : Chart) (rs : List Member) (v : (ProfileField.certificate c rs).witness), AgreesWithPaper c rs v.val)
    (j : Fin (LinkedPotentials.parameters ls)) (hj : j ∈ (LinkedPotentials.potentialLayout ls).active)
    (q : Fin (LinkedPotentials.parameters ls) → ℝ) (σ : ℝ) (y : Space) :
    let f := (dataView (linkedAdjoint ls)).pipeMaps (adjointValue (OffsetEnclosure.adjointLayout ls.base) j)
    ((energySampleView view (LinkedPotentials.parameters ls)).pipeMaps f).eval (sampleArgs w q σ y) =
      .cons (vectorTensor (((LinkedPotentials.reduction ls link.val B).adjointDefect j).field σ y)) .nil := by
  intro f
  exact (TensorMap.pipeMaps_eval _ _ _).trans ((congrArg f.eval (viewPoint_eval ls view w link.val same q σ y)).trans
    (linkedAdjointValue_eval ls link B agree j hj q σ y))

/-- The selected tangent value keeps the same moving phase and spatial
query when its field data are projected from a larger candidate. -/
theorem linkedTangentValueOnView_eval (ls : LinkedPotentials.Layout n)
    (view : TensorMap [P] [LinkedPotentials.Data ls]) (w : Tensor P)
    (link : (LinkedPotentials.certificate ls).witness) (same : PotentialEntry.read view w = link.val)
    (B : ReductionEntries (LinkedPotentials.parameters ls))
    (agree : ∀ (c : Chart) (rs : List Member) (v : (ProfileField.certificate c rs).witness), AgreesWithPaper c rs v.val)
    (j i : Fin (LinkedPotentials.parameters ls)) (q : Fin (LinkedPotentials.parameters ls) → ℝ) (σ : ℝ) (y : Space) :
    let tc := OffsetEnclosure.shiftLayout ls.base
    let p := (linkedBase ls).pipeMaps (OffsetEnclosure.familyInput ls.base)
    let f := (dataView p).pipeMaps (movedTangentValue tc.chart tc.centre tc.tangents (i.cast tc.arity.symm))
    ((energySampleView view (LinkedPotentials.parameters ls)).pipeMaps f).eval (sampleArgs w q σ y) =
      .cons (vectorTensor (((LinkedPotentials.reduction ls link.val B).adjointDefect j).free q i σ y)) .nil := by
  intro tc p f
  exact (TensorMap.pipeMaps_eval _ _ _).trans ((congrArg f.eval (viewPoint_eval ls view w link.val same q σ y)).trans
    (linkedTangentValue_eval ls link B agree j i q σ y))

/-- The centre secants retain their exact limit after projecting just the
field coefficients from the parent certificate. -/
theorem linkedCentreOnView_ae_tendsto
    (ls : LinkedPotentials.Layout n) (view : TensorMap [P] [LinkedPotentials.Data ls]) (w : Tensor P)
    (link : (LinkedPotentials.certificate ls).witness) (same : PotentialEntry.read view w = link.val)
    (B : ReductionEntries (LinkedPotentials.parameters ls))
    (agree : ∀ (c : Chart) (rs : List Member) (v : (ProfileField.certificate c rs).witness), AgreesWithPaper c rs v.val)
    (symmetry : ∀ (c : Chart) (rs : List Member) (v : (ProfileField.certificate c rs).witness) (Q : Tensor (Vec c.parameters)),
      ConjugateKeys (movedShapeParams c rs v.val Q) (givenJets c rs v.val).model ∧
      FlipKeys (movedShapeParams c rs v.val Q) (givenJets c rs v.val).model)
    (j : Fin (LinkedPotentials.parameters ls)) (hj : j ∈ (LinkedPotentials.potentialLayout ls).active)
    (q : Fin (LinkedPotentials.parameters ls) → ℝ) :
    let weight := packedEntry (InstantiationCandidate.shiftTable ls.base
      (ReductionCandidate.core ls.base (LinkedPotentials.baseData ls link.val))) 0 ScalarField.weight.column
    let r := (LinkedPotentials.reduction ls link.val B).adjointDefect j
    ∀ᵐ y : Space ∂volume, ∀ σ : ℝ, Filter.Tendsto
      (radialSecantSample (secantOnView view (linkedCentreSecant ls j)) w q σ y) (𝓝[>] (0 : ℝ))
      (𝓝 (remainderField weight (r.centreResidual q) r.pinFlux r.centrePotential σ y)) := by
  intro weight r
  exact pullSecantLimit view (linkedCentreSecant ls j) w q link.val same _ _ rfl
    (linkedCentre_ae_tendsto ls link B j hj q agree symmetry)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
