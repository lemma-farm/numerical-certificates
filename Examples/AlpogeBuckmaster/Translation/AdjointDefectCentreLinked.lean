import Translation.AdjointDefectCentreLinkedData
import Translation.AdjointDefectCentreTransportEval
import Translation.AdjointDefectCentreSample

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode DefectFields ProfileField
open Breakdown Breakdown.AdjointDefect Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem FourierReference MeasureTheory
open ShiftEnclosure (packedEntry vectorTensor)
open private linkedAdjoint linkedFrequency linkedWeight linkedPinCoefficient linkedTransport
  linkedAdjointWitness linkedFamilyWitness linkedAdjointWitness_eq linkedFamilyWitness_eq
  linkedFrequency_eval linkedWeight_eval linkedPinCoefficient_eval dataView dataView_sample_eval
  from Translation.AdjointDefectCentreLinkedData
open private shared_shape from Auxiliary.AdjointEnclosureField
open scoped ContDiff Topology

noncomputable section
set_option maxHeartbeats 1900000

/-- The exact secants on the installed reduction candidate converge to the
paper centre remainder on a common full-measure spatial set. -/
theorem linkedCentre_ae_tendsto (s : LinkedPotentials.Layout n) (w : (LinkedPotentials.certificate s).witness)
    (B : ReductionEntries (LinkedPotentials.parameters s))
    (j : Fin (LinkedPotentials.parameters s)) (hj : j ∈ (LinkedPotentials.potentialLayout s).active)
    (q : Fin (LinkedPotentials.parameters s) → ℝ)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (symmetry : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness) (Q : Tensor (Vec c.parameters)),
      let P := ProfileField.movedShapeParams c rs v.val Q
      let D := (ProfileField.givenJets c rs v.val).model
      ConjugateKeys P D ∧ FlipKeys P D)
    :
    let wgt := packedEntry (InstantiationCandidate.shiftTable s.base
      (ReductionCandidate.core s.base (LinkedPotentials.baseData s w.val))) 0 ScalarField.weight.column
    let r := (LinkedPotentials.reduction s w.val B).adjointDefect j
    ∀ᵐ y : Space ∂volume, ∀ σ, Filter.Tendsto
      (radialSecantSample (linkedCentreSecant s j) w.val q σ y) (𝓝[>] (0 : ℝ))
      (𝓝 (remainderField wgt (r.centreResidual q) r.pinFlux r.centrePotential σ y)) := by
  intro weight r
  let p := LinkedPotentials.potentialLayout s
  let pw := LinkedPotentials.potentialWitness s w
  let red := LinkedPotentials.baseData s w.val
  let rows := (ReductionCandidate.reduction s.base red B).adjointDefect
  let am := OffsetEnclosure.adjointLayout s.base
  let aw := linkedAdjointWitness s w
  let tc := OffsetEnclosure.shiftLayout s.base
  let fw := linkedFamilyWitness s w
  let hZ := (dataView (linkedAdjoint s)).pipeMaps (adjointHessian am j)
  let lZ := hZ.pipeMaps laplacian
  let gs := pinDivergence (linkedPinCoefficient s j) (generatorHessian p)
  apply centre_ae_tendsto p pw ProfileKey.azimuthOrder j hj rows weight q
    (linkedWeight s) (linkedTransport s j) lZ gs
  have hja : j ∈ AdjointShape.activeSet am := hj
  let a := AdjointShape.fieldWitness am aw j hja
  have aj := symmetry _ _ a (fun _ => 0)
  dsimp only at aj
  rw [movedShapeParams_zero] at aj
  have sh : shapeParams am.chart (am.members j) a.val = (AdjointShape.decode am aw.val).params :=
    shared_shape am aw.val j
  rw [sh] at aj
  have az := adjointHessian_ae am aw j hja aj.1 aj.2
  have dz := adjointJacobian_ae am aw j hja aj.1 aj.2
  let c := centreWitness tc.chart tc.centre tc.tangents tc.arity fw
  let Qvec : Tensor (Vec (LinkedPotentials.parameters s)) := fun i => q (i 0)
  have sc := symmetry _ _ c Qvec
  have dc := movedCentreJacobian_ae tc.chart tc.centre tc.tangents tc.arity fw q sc.1 sc.2
  have perGenerator (l : Fin (LinkedPotentials.parameters s)) : ∀ᵐ y : Space ∂volume, ∀ σ : ℝ,
      ContDiffAt ℝ 2 ((r.pins.generator l) σ) y ∧
        (generatorHessian p l).eval (sampleArgs w.val q σ y) =
          .cons (hessianTensor (secondDeriv (r.pins.generator l σ) y)) .nil := by
    let v := generatorProfileWitness p pw l
    have gl := symmetry _ _ v (fun _ => 0)
    dsimp only at gl
    rw [movedShapeParams_zero] at gl
    filter_upwards [generatorHessian_ae p pw ProfileKey.azimuthOrder l gl.1 gl.2] with y hy σ
    exact hy q σ
  have gg : ∀ᵐ y : Space ∂volume, ∀ l ∈ (Finset.univ : Finset (Fin (LinkedPotentials.parameters s))),
      ∀ σ : ℝ, ContDiffAt ℝ 2 ((r.pins.generator l) σ) y ∧
        (generatorHessian p l).eval (sampleArgs w.val q σ y) =
          .cons (hessianTensor (secondDeriv (r.pins.generator l σ) y)) .nil := by
    rw [Filter.eventually_all_finset]
    exact fun l _ => perGenerator l
  simp only [Finset.mem_univ, true_implies] at gg
  filter_upwards [az,dz,dc,gg] with y hz hdz hdc hgs σ
  have tp : (linkedTransport s j).eval (sampleArgs w.val q σ y) =
      .cons (vectorTensor (r.centreResidual q σ y)) .nil := by
    unfold linkedTransport
    apply centreTransportSample_eval r q σ y w.val
    · exact linkedFrequency_eval s w.val B j q σ y
    · rw [dataView_sample_eval, ← linkedAdjointWitness_eq s w]
      exact adjointValue_eval am aw.val j (agree _ _ a) q σ y
    · rw [dataView_sample_eval, ← linkedAdjointWitness_eq s w]
      exact adjointTime_eval am aw j hja (agree _ _ a) q σ y
    · rw [dataView_sample_eval, ← linkedAdjointWitness_eq s w]
      exact hdz q σ
    · rw [dataView_sample_eval, ← linkedFamilyWitness_eq s w]
      exact movedCentreValue_eval tc.chart tc.centre tc.tangents tc.arity fw.val (agree _ _ c) q σ y
    · rw [dataView_sample_eval, ← linkedFamilyWitness_eq s w]
      exact hdc σ
  have lap : lZ.eval (sampleArgs w.val q σ y) =
      .cons (vectorTensor (secondDerivTrace (secondDeriv (r.field σ) y))) .nil := by
    unfold lZ hZ
    rw [TensorMap.pipeMaps_eval, dataView_sample_eval, ← linkedAdjointWitness_eq s w, (hz q σ).2]
    exact laplacian_eval _
  have pin : gs.eval (sampleArgs w.val q σ y) = .cons (vectorTensor
      (∑ l, r.pinCoef l • generatorDiv (secondDeriv (r.pins.generator l σ) y))) .nil := by
    exact pinDivergence_eval _ _ _ _ _
      (fun l => linkedPinCoefficient_eval s w.val j l q σ y) (fun l => (hgs l σ).2)
  refine ⟨((hz q σ).1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num), ?_,
    linkedWeight_eval s w.val q σ y, tp, lap, pin⟩
  intro l
  exact ((hgs l σ).1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
