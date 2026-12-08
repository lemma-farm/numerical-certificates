import Translation.ProfileHessian
import Translation.MemberPhaseHess
import Translation.MemberReducedHess

namespace AlpogeBuckmaster.Translation.ProfileField

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open VelocityProduct (Jet phaseTensor vectorTensor)
open VelocityHessian FourierReference
open private space_ne_zero from Translation.PressureEvaluation
noncomputable section

/-- Both Cartesian directions of one decoded member, together with its
smoothness at each point outside the common mirror knots. -/
theorem memberDirectionJet_eval (c : Chart) (pre : List Member) (r : Member) (post : List Member)
    (w : (certificate c (pre ++ r :: post)).witness) (q : Tensor (Vec c.parameters))
    (σ : ℝ) (y v z : Space)
    (hn : KnotZero.planeOf y ∉ mirrorKnots
      (movedShapeParams c (pre ++ r :: post) w.val q) (givenJets c (pre ++ r :: post) w.val).model) :
    let P := movedShapeParams c (pre ++ r :: post) w.val q
    let D := (givenJets c (pre ++ r :: post) w.val).model
    let A := D.amp r.paperKey
    let program := directionJet c r (memberPhaseHess c r) (memberReducedHess c r)
    let input := directionInputs c r (memberData c pre r post w.val) q σ y v z
    ContDiffAt ℝ 2 (keyVector P r.paperKey A σ) y ∧ ∀ i,
      VelocityProduct.readVector (program.eval input) i =
        ⟨keyVector P r.paperKey A σ y i, fderiv ℝ (keyVector P r.paperKey A σ) y v i,
          fderiv ℝ (keyVector P r.paperKey A σ) y z i, keyHess P r.paperKey A σ y v z i⟩ := by
  intro P D A program input
  let rs := pre ++ r :: post
  let J := givenJets c rs w.val
  let a := (J.data r.paperKey).toAmp
  have key : r.paperKey ∈ J.keys := by simp [J, rs, givenJets_keys]
  have modelKey : r.paperKey ∈ D.keys := by
    change r.paperKey ∈ orbitClosure J.keys
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ key))
  have amp : A = a := model_amp_repr J r.paperKey key
  have field := fieldInterior_of_outside_mirror P D y (shapeParams_valid c rs w).chartLength_pos hn
  have inside : VelocityChart.KeyInterior P a y := amp ▸ field.2.2 r.paperKey modelKey
  have phaseSmooth := movedKeyPhase_contDiffAt c rs w q r.paperKey σ y field.1
  have phase := memberPhaseHess_eval c pre post r w q σ y v z field.1
  have reduced := memberReducedHess_eval c pre r post w q σ y v z field.1 inside field.2.1
  have hy := space_ne_zero field.1
  rw [amp]
  refine ⟨VelocityProduct.keyVector_contDiffAt P r.paperKey a σ y hy phaseSmooth reduced.2, ?_⟩
  intro i
  exact directionJet_eval c r (memberPhaseHess c r) (memberReducedHess c r)
    (memberData c pre r post w.val) q σ y v z hy P a phaseSmooth reduced.2 phase reduced.1 i

/-- The packed representative replays are the actual key Hessians outside
the same mirror knots used by the full physical and Fourier maps. -/
theorem representativeHessians (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) : RepresentativeHessians c rs w q := by
  intro pre r post heq σ y i j l hn
  subst rs
  change (((hessianRepresentative c) r).eval
    (memberInputs c r (memberData c pre r post w.val) q σ y)).get .here (vecCoord (index (i,j,l))) = _
  rw [hessianRepresentative, representative_eval]
  exact congrArg Jet.mixed ((memberDirectionJet_eval c pre r post w q σ y (unitVector j) (unitVector l) hn).2 i)

/-- The directly computed physical Hessian uses the paper's exact value
at every point, including the assigned zero values on mirror knots. -/
theorem givenHessianMap_eval (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space)
    (conj : ConjugateKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model)
    (flip : FlipKeys (movedShapeParams c rs w.val q) (givenJets c rs w.val).model) :
    let P := movedShapeParams c rs w.val q
    let D := (givenJets c rs w.val).model
    (givenHessianMap c rs).eval (hessianInputs c rs w.val q σ y) =
      .cons (fun a => knotZeroHess P D σ y (unitVector (a 1)) (unitVector (a 2)) (a 0)) .nil :=
  givenHessianMap_eval_of_reps c rs w q σ y (representativeHessians c rs w q) conj flip

end
end AlpogeBuckmaster.Translation.ProfileField
