import Certificate.AdjointDefectPinError
import Translation.FiniteMatrixMaps
import Translation.AdjointDefectCylSecants
import Translation.DecodedProfileEval
import Translation.AdjointDefectPotential

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect ProfileField
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open ShiftEnclosure (vectorTensor)
open PotentialEvaluation (sumVectors_eval cylindricalField)
open private subtractEval from Translation.AdjointDefectLipschitz
open private to_vector_tuple forgetParameter from Translation.AdjointDefectPotential
open private tuple_one from Translation.PotentialCylEval
open private sum_coord from Translation.DefectFieldsCoordinates
open private coordGate coordGate_eq from Translation.FiniteMatrixMaps
noncomputable section

set_option maxHeartbeats 800000

/-- The fixed generator in the installed pin row uses zero parameter motion
and the compact field's coefficient view. -/
theorem generatorField_eval (s : PotentialEntry.Layout P n k) (v : Tensor P) (m : ℕ)
    (l : Fin k) (σ : ℝ) (y : Space)
    (agree : let g := s.generator l
      ProfileField.AgreesWithPaper g.chart (g.members.map CompactMember.rep) (PotentialEntry.read g.data v)) :
    (generatorField s l).eval (fieldPoint v σ y) =
      .cons (vectorTensor ((PotentialEntry.decodePinShape s v m).pinData.generator l σ y)) .nil := by
  let g := s.generator l
  let rs := g.members.map CompactMember.rep
  let w := PotentialEntry.read g.data v
  apply to_vector_tuple
  intro i
  simp only [generatorField, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  have eq : ((g.data.eval (.cons v .nil)).append
      (.cons (a := Vec g.chart.parameters) (fun _ => 0) (.cons (a := R0) (fun _ => σ)
        (.cons (vectorTensor y) .nil)))) =
      .cons w (.cons (fun _ => 0) (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))) := by
    rw [tuple_one (g.data.eval _)]
    rfl
  change ((ProfileField.evaluate g.chart rs).eval
    ((g.data.eval (.cons v .nil)).append
      (.cons (a := Vec g.chart.parameters) (fun _ => 0) (.cons (a := R0) (fun _ => σ)
        (.cons (vectorTensor y) .nil))))).get .here (vecCoord i) = _
  rw [eq, agree (fun _ => 0) σ y i]
  have noMove : ProfileField.movedShapeParams g.chart rs w (fun _ => 0) =
      ProfileField.shapeParams g.chart rs w := by
    simp [ProfileField.movedShapeParams, movedParams, phaseRate, ProfileField.shapeParams]
  rw [noMove]
  rfl

attribute [local irreducible] generatorField cylindricalField

private theorem pinErrorTerm_eval (s : PotentialEntry.Layout P n k)
    (w : (PotentialEntry.certificate s).witness)
    (coef : TensorMap [P] [Vec k]) (c : Fin k → ℝ)
    (cEval : coef.eval (.cons w.val .nil) = .cons (fun u => c (u 0)) .nil)
    (m : ℕ) (i : Fin 3) (j : Fin k) (σ : ℝ) (y : Space)
    (agree : let g := s.generator j
      ProfileField.AgreesWithPaper g.chart (g.members.map CompactMember.rep) (PotentialEntry.read g.data w.val)) :
    ((pinErrorTerm s coef m j).eval (fieldPoint w.val σ y)).get .here (vecCoord i) =
      (c j • ((PotentialEntry.decodePinShape s w.val m).pinData.potential j σ y -
        (PotentialEntry.decodePinShape s w.val m).pinData.generator j σ y)) i := by
  let r := PotentialEntry.decodePinShape s w.val m
  let a := r.pinData.potential j σ y
  let b := r.pinData.generator j σ y
  have h₁ : (cylindricalField (PotentialEntry.cylindrical s j) m).eval (fieldPoint w.val σ y) =
      .cons (vectorTensor a) .nil :=
    cylindricalField_tuple_eval _ (PotentialEntry.cylindricalWitness s w j) m σ y
  have h₂ : (generatorField s j).eval (fieldPoint w.val σ y) = .cons (vectorTensor b) .nil :=
    generatorField_eval s w.val m j σ y agree
  have hc : coef.eval ((pinErrorData P).eval (fieldPoint w.val σ y)) =
      .cons (fun u => c (u 0)) .nil := cEval
  simp only [pinErrorTerm, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, h₁, h₂, Tuple.append,
    subtractEval, hc]
  change (∑ u : Coord [3], ∑ v : Coord [k],
    (a-b) (u 0)*c (v 0)*coordGate (v 0) j*coordGate i (u 0)) = _
  simp_rw [sumVector]
  change (∑ u : Fin 3, ∑ v : Fin k, (a-b) u*c v*coordGate v j*coordGate i u) =
    c j*(a-b) i
  simp [coordGate_eq,mul_ite,mul_comm]

attribute [local irreducible] pinErrorTerm

theorem pinErrorField_eval (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (coef : TensorMap [P] [Vec k]) (c : Fin k → ℝ)
    (cEval : coef.eval (.cons w.val .nil) = .cons (fun u => c (u 0)) .nil)
    (m : ℕ) (σ : ℝ) (y : Space)
    (agree : ∀ j, let g := s.generator j
      ProfileField.AgreesWithPaper g.chart (g.members.map CompactMember.rep) (PotentialEntry.read g.data w.val)) :
    let r := PotentialEntry.decodePinShape s w.val m
    (pinErrorField s coef m).eval (fieldPoint w.val σ y) =
      .cons (vectorTensor (∑ j, c j • (r.pinData.potential j σ y - r.pinData.generator j σ y))) .nil := by
  intro r
  apply to_vector_tuple
  intro i
  rw [pinErrorField, sumVectors_eval, ← Fin.sum_univ_def, sum_coord]
  exact Finset.sum_congr rfl fun j _ => pinErrorTerm_eval s w coef c cEval m i j σ y (agree j)

def pinErrorEnergyLayout (s : PotentialEntry.Layout P n k) (coef : TensorMap [P] [Vec k])
    (azimuth : ℕ) (layout : EnergyLayout P shells k) : EnergyLayout P shells k :=
  {layout with sample := (forgetParameter P k).pipeMaps (pinErrorField s coef azimuth)}

attribute [local irreducible] pinErrorField

/-- Use the packed pin-error vector itself as the sample in the radial norm
test. The two fields and the pin coefficients are decoded from one tensor. -/
def pinErrorEnergy (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (coef : TensorMap [P] [Vec k]) (c : Fin k → ℝ)
    (cEval : coef.eval (.cons w.val .nil) = .cons (fun u => c (u 0)) .nil) (azimuth : ℕ)
    (agree : ∀ j, let g := s.generator j
      ProfileField.AgreesWithPaper g.chart (g.members.map CompactMember.rep) (PotentialEntry.read g.data w.val))
    (layout : EnergyLayout P shells k) (v : (energyCertificate (pinErrorEnergyLayout s coef azimuth layout)).witness)
    (same : v.val = w.val)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w.val) i <
      vectorEntry (read layout.knots w.val) (i+1)) :
    let p := (PotentialEntry.decodePinShape s w.val azimuth).pinData
    EnergyChecks w.val shells (Set.univ : Set (Fin k → ℝ)) (fun _ σ y =>
      ‖∑ l, c l • (p.potential l σ y - p.generator l σ y)‖^2) (cap layout w.val) := by
  intro p
  refine ⟨pinErrorEnergyLayout s coef azimuth layout, same ▸ v.property, origin, ordered, rfl, ?_⟩
  intro q _ σ _ y
  let F := ∑ l, c l • (p.potential l σ y - p.generator l σ y)
  have sample : sampleVector (pinErrorEnergyLayout s coef azimuth layout) w.val q σ y = F := by
    have ev : ((pinErrorEnergyLayout s coef azimuth layout).sample.eval (sampleArgs w.val q σ y)) =
        .cons (vectorTensor F) .nil := by
      simp only [pinErrorEnergyLayout, TensorMap.pipeMaps_eval]
      have inputs : (forgetParameter P k).eval (sampleArgs w.val q σ y) = fieldPoint w.val σ y := rfl
      rw [inputs]
      exact pinErrorField_eval s w coef c cEval azimuth σ y agree
    unfold sampleVector
    rw [ev]
    rfl
  rw [sample]


end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
