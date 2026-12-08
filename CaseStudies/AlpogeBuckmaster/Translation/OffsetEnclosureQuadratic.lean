import Translation.OffsetEnclosureProgramInputs
import Translation.OffsetEnclosureVelocity

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open ShiftEnclosure (vectorTensor)
open private addVectors from Certificate.ProfileTime
open private eval_add from Auxiliary.AffineEvaluation
noncomputable section

abbrev Agrees := ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
  (f : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs f.val

def linkedOffset (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) (O : OffsetExpansionEntry (count s)) :=
  AdjointLinks.withAffine (shiftLayout s) (LinkedInstantiation.freqTable s (ReductionCandidate.core s w))
    (ReductionCandidate.links s w) O

def JacobianAt (s : Layout n) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space)
    (w : Tensor (ReductionCandidate.Data s)) (jet : SpatialJet s) (F : ℝ → Space → Space) : Prop :=
  (jet.eval (fieldInput s w q t y)).get .here = fun u : Coord [3,3] => DefectFields.jacobian F t y (u 0) (u 1)

private theorem two (x : Tuple Tensor [A,B]) : x = .cons (x.get .here) (.cons (x.get (.next .here)) .nil) := by
  cases x with | cons _ tail =>
    cases tail with | cons _ empty => cases empty; rfl

set_option maxHeartbeats 800000 in
/-- The quadratic term consumes exact time and tangent fields from the
candidate. Its only spatial inputs are the two tangent Jacobians. -/
theorem orderedQuadratic_eq (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (O : OffsetExpansionEntry (count s)) (agree : Agrees) (i l : Fin (count s))
    (first second : SpatialJet s) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space)
    (hWi : DifferentiableAt ℝ (DefectFields.tangentProfile (profile s (baseData s m w.val)) i t) y)
    (hWl : DifferentiableAt ℝ (DefectFields.tangentProfile (profile s (baseData s m w.val)) l t) y)
    (J_i : JacobianAt s q t y (baseData s m w.val) first
      (DefectFields.tangentProfile (profile s (baseData s m w.val)) i))
    (J_l : JacobianAt s q t y (baseData s m w.val) second
      (DefectFields.tangentProfile (profile s (baseData s m w.val)) l)) :
    let b := baseData s m w.val
    DefectFields.asSpace (((orderedQuadratic s i l first second).eval (fieldInput s b q t y)).get .here) =
      (linkedOffset s b O).orderedQuadratic (profile s b) i l t y := by
  intro b
  unfold orderedQuadratic
  rw [TensorMap.pipeMaps_eval]
  apply DefectFields.orderedQuadratic_matches _ _ i l t y hWi hWl
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  have wi := tangentVelocityJet_eq s m w i agree q t y
  have wl := tangentVelocityJet_eq s m w l agree q t y
  dsimp only at wi wl
  rw [frequencyRow_eq, wi, wl]
  rw [two (first.eval (fieldInput s b q t y)), two (second.eval (fieldInput s b q t y))]
  change Tuple.cons _ (.cons _ (.cons _ (.cons _
    (.cons ((first.eval (fieldInput s b q t y)).get .here)
      (.cons ((second.eval (fieldInput s b q t y)).get .here) .nil))))) = _
  rw [show (first.eval (fieldInput s b q t y)).get .here = _ from J_i,
      show (second.eval (fieldInput s b q t y)).get .here = _ from J_l]
  simp only [DefectFields.orderedQuadraticInput, DefectFields.quadraticInput, DefectFields.quadraticArguments,
    linkedOffset, AdjointLinks.withAffine, ShapeValues.frequencyTangent, ShiftEnclosure.packedEntry,
    Nat.zero_add, Nat.add_assoc, Nat.add_comm i.val 1]
  rfl

attribute [local irreducible] TensorMap.eval

set_option maxHeartbeats 800000 in
theorem quadraticCoefficient_eq (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (O : OffsetExpansionEntry (count s)) (agree : Agrees) (i l : Fin (count s))
    (first second : SpatialJet s) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space)
    (hWi : DifferentiableAt ℝ (DefectFields.tangentProfile (profile s (baseData s m w.val)) i t) y)
    (hWl : DifferentiableAt ℝ (DefectFields.tangentProfile (profile s (baseData s m w.val)) l t) y)
    (J_i : JacobianAt s q t y (baseData s m w.val) first
      (DefectFields.tangentProfile (profile s (baseData s m w.val)) i))
    (J_l : JacobianAt s q t y (baseData s m w.val) second
      (DefectFields.tangentProfile (profile s (baseData s m w.val)) l)) :
    let b := baseData s m w.val
    DefectFields.asSpace (((quadraticCoefficient s i l first second).eval (fieldInput s b q t y)).get .here) =
      (linkedOffset s b O).quadraticCoefficient (profile s b) i l t y := by
  intro b
  have a := orderedQuadratic_eq s m w O agree i l first second q t y hWi hWl J_i J_l
  have b' := orderedQuadratic_eq s m w O agree l i second first q t y hWl hWi J_l J_i
  dsimp only at a b'
  unfold quadraticCoefficient OffsetExpansionEntry.quadraticCoefficient
  by_cases diag : i = l
  · subst l
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact a
  · rw [ite_eq_right diag, ite_eq_right diag, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    let U := (orderedQuadratic s i l first second).eval (fieldInput s b q t y)
    let V := (orderedQuadratic s l i second first).eval (fieldInput s b q t y)
    have sum : DefectFields.asSpace ((addVectors.eval (U.append V)).get .here) =
        DefectFields.asSpace (U.get .here) + DefectFields.asSpace (V.get .here) := by
      ext j
      exact eval_add U V j
    change DefectFields.asSpace ((addVectors.eval (U.append V)).get .here) = _
    exact sum.trans (congrArg₂ (· + ·) a b')

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
