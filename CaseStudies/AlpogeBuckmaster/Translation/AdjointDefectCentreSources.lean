import Translation.AdjointDefectCentreProfiles
import Translation.ProfileHessianMembers
import Translation.PotentialEntries
import Translation.AdjointDefectTime

namespace AlpogeBuckmaster.Translation.ProfileField

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.AdjointDefect FourierReference MeasureTheory
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 1000000

/-- On the common smooth cells the full decoded field is twice differentiable,
and its packed Hessian is the derivative of its actual spatial Jacobian. -/
theorem givenHessianMap_secondDeriv_at (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space)
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (hn : KnotZero.planeOf y ∉ mirrorKnots (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ContDiffAt ℝ 2 (shapeInfoField P D σ) y ∧
      (givenHessianMap c rs).eval (hessianInputs c rs w.val q σ y) =
        .cons (fun a => secondDeriv (shapeInfoField P D σ) y (unitVector (a 1)) (unitVector (a 2)) (a 0)) .nil := by
  intro P D
  have src (k : FieldKey) (hk : k ∈ (givenJets c rs w.val).keys) (x : Space)
      (hx : KnotZero.planeOf x ∉ mirrorKnots P D) :
      ContDiffAt ℝ 2 (keyVector P k (D.amp k) σ) x := by
    have repr : k ∈ (rs.map Member.paperKey).toFinset := (givenJets_keys c rs w.val) ▸ hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp repr)
    obtain ⟨pre,post,e⟩ := List.append_of_mem hr
    subst rs
    exact (memberDirectionJet_eval c pre r post w q σ x 0 0 hx).1
  have reg := smoothKeys_of_representatives P (givenJets c rs w.val) σ conj flip src y hn
  constructor
  · change ContDiffAt ℝ 2 (realPartVec ∘ fun x => ∑ k ∈ D.keys, keyVector P k (D.amp k) σ x) y
    exact realPartVec.contDiff.contDiffAt.comp y (ContDiffAt.sum reg)
  · rw [givenHessianMap_eval c rs w q σ y conj flip]
    have away : KnotZero.planeOf y ∉ mirrorKnots P D := hn
    rw [show knotZeroHess P D σ y = shapeHess P D σ y from
      by simp only [knotZeroHess, KnotZero.zeroOn, ite_eq_right away], shapeHess_eq_of_smooth_keys P D σ y reg]

theorem givenHessianMap_secondDeriv_ae (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters))
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    ∀ᵐ y : Space ∂volume, ∀ σ : ℝ,
      ContDiffAt ℝ 2 (shapeInfoField P D σ) y ∧
        (givenHessianMap c rs).eval (hessianInputs c rs w.val q σ y) =
          .cons (fun a => secondDeriv (shapeInfoField P D σ) y (unitVector (a 1)) (unitVector (a 2)) (a 0)) .nil := by
  intro P D
  filter_upwards [VelocityChart.ae_awayFromMirrorKnots P D] with y hy σ
  exact givenHessianMap_secondDeriv_at c rs w q σ y conj flip hy

theorem movedShapeParams_zero (c : Chart) (rs : List Member) (v : Tensor (Data c rs)) :
    movedShapeParams c rs v (fun _ => 0) = shapeParams c rs v := by
  simp [movedShapeParams, Breakdown.CellReduction.Instantiation.movedParams,
    Breakdown.CellReduction.Instantiation.phaseRate, shapeParams]

end
end AlpogeBuckmaster.Translation.ProfileField

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode DefectFields Breakdown Breakdown.CertCell.GivenShape
open Breakdown.PotentialShape Breakdown.AdjointDefect ProfileField FourierReference MeasureTheory
open scoped ContDiff
open private shared_shape from Auxiliary.AdjointEnclosureField
open private adjointTimeArgs_eval from Translation.AdjointDefectTime

noncomputable section
set_option maxHeartbeats 1000000

def adjointHessian (s : AdjointShape.Layout k) (j : Fin k) :
    TensorMap [AdjointShape.Data s,Vec k,R0,Vec 3] [H3] :=
  (adjointTimeArgs s j).pipeMaps (givenHessianMap s.chart (s.members j))

def generatorHessian (s : PotentialEntry.Layout P n k) (l : Fin k) :
    TensorMap [P,Vec k,R0,Vec 3] [H3] :=
  let g := s.generator l
  let reps := g.members.map CompactMember.rep
  let data : TensorMap [P,Vec k,R0,Vec 3] [P] :=
    tensorMap [w,_q,_σ,_y] => yieldTensors [w]
  let query : TensorMap [P,Vec k,R0,Vec 3] [Vec g.chart.parameters,R0,Vec 3] :=
    tensorMap [_w,_q,σ,y] =>
      letTensor zero : Vec g.chart.parameters := ∑ᵀ (_i) over [] => 0;
      yieldTensors [zero,σ,y]
  ((data.pipeMaps g.data).pairMaps query).pipeMaps (givenHessianMap g.chart reps)

def generatorProfileWitness (s : PotentialEntry.Layout P n k)
    (w : (PotentialEntry.certificate s).witness) (l : Fin k) :
    let g := s.generator l
    (ProfileField.certificate g.chart (g.members.map CompactMember.rep)).witness :=
  compactField_base _ _ _ (PotentialEntry.generatorWitness s w l)

/-- The fixed adjoint Hessian reads the same field projection as the time derivative. -/
theorem adjointHessian_ae (s : AdjointShape.Layout k) (w : (AdjointShape.certificate s).witness)
    (j : Fin k) (hj : j ∈ AdjointShape.activeSet s)
    (conj : ConjugateKeys (AdjointShape.decode s w.val).params ((AdjointShape.decode s w.val).field j))
    (flip : FlipKeys (AdjointShape.decode s w.val).params ((AdjointShape.decode s w.val).field j)) :
    let Z := shapeInfoField (AdjointShape.decode s w.val).params ((AdjointShape.decode s w.val).field j)
    ∀ᵐ y : Space ∂volume, ∀ (q : Fin k → ℝ) (σ : ℝ),
      ContDiffAt ℝ 2 (Z σ) y ∧
        (adjointHessian s j).eval (sampleArgs w.val q σ y) =
          .cons (fun a => secondDeriv (Z σ) y (unitVector (a 1)) (unitVector (a 2)) (a 0)) .nil := by
  intro Z
  let v := AdjointShape.fieldWitness s w j hj
  have eq : movedShapeParams s.chart (s.members j) v.val (fun _ => 0) = (AdjointShape.decode s w.val).params :=
    (movedShapeParams_zero _ _ _).trans (shared_shape s w.val j)
  have h := givenHessianMap_secondDeriv_ae s.chart (s.members j) v (fun _ => 0) (eq.symm ▸ conj) (eq.symm ▸ flip)
  dsimp only at h
  rw [eq] at h
  filter_upwards [h] with y hy q σ
  simp only [adjointHessian, TensorMap.pipeMaps_eval, adjointTimeArgs_eval]
  exact hy σ

/-- The generator block uses the actual pin generator and its own certified knot set. -/
theorem generatorHessian_ae (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (m : ℕ) (l : Fin k)
    (conj : ConjugateKeys ((PotentialEntry.decodePinShape s w.val m).params l)
      ((PotentialEntry.decodePinShape s w.val m).generators l))
    (flip : FlipKeys ((PotentialEntry.decodePinShape s w.val m).params l)
      ((PotentialEntry.decodePinShape s w.val m).generators l)) :
    let G := (PotentialEntry.decodePinShape s w.val m).pinData.generator l
    ∀ᵐ y : Space ∂volume, ∀ (q : Fin k → ℝ) (σ : ℝ),
      ContDiffAt ℝ 2 (G σ) y ∧
        (generatorHessian s l).eval (sampleArgs w.val q σ y) =
          .cons (fun a => secondDeriv (G σ) y (unitVector (a 1)) (unitVector (a 2)) (a 0)) .nil := by
  intro G
  let g := s.generator l
  let v := generatorProfileWitness s w l
  have eq : movedShapeParams g.chart (g.members.map CompactMember.rep) v.val (fun _ => 0) =
      (PotentialEntry.decodePinShape s w.val m).params l := movedShapeParams_zero _ _ _
  have h := givenHessianMap_secondDeriv_ae g.chart (g.members.map CompactMember.rep) v
    (fun _ => 0) (eq.symm ▸ conj) (eq.symm ▸ flip)
  dsimp only at h
  rw [eq] at h
  filter_upwards [h] with y hy q σ
  refine ⟨(hy σ).1, ?_⟩
  simp only [generatorHessian, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  have material :
      (g.data.eval (.cons w.val .nil)) = .cons (PotentialEntry.read g.data w.val) .nil := by
    change _ = Tuple.cons (F := Tensor) ((g.data.eval (.cons w.val .nil)).get .here) .nil
    generalize g.data.eval (.cons w.val .nil) = x
    cases x with | cons a b => cases b; rfl
  change (givenHessianMap g.chart (g.members.map CompactMember.rep)).eval
    ((g.data.eval (.cons w.val .nil)).append
      (.cons (a := Vec g.chart.parameters) (fun _ => 0)
        (.cons (a := R0) (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))) = _
  rw [material]
  exact (hy σ).2

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
