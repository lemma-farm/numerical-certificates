import Auxiliary.RowShift
import Auxiliary.ProfilePhase
import Auxiliary.ShiftScalars
import Translation.StepPhaseDerivative
import Translation.OriginShape

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode ProfileField
noncomputable section

/-- The family block read by the shift evaluator. -/
def familyData (s : Layout) (w : Tensor (Data s)) : Tensor (FamilyData s.chart s.centre s.tangents) :=
  (slice (.here : Slot [Data s] _) scalarWidth).eval (.cons w .nil)

/-- The independent reference block read by the shift evaluator. -/
def referenceData (s : Layout) (w : Tensor (Data s)) : Tensor (ProfileField.Data (refC s) s.refMembers) :=
  (slice (.here : Slot [Data s] _) (offRef s)).eval (.cons w .nil)

attribute [local irreducible] Region.Mem

private theorem profileBlocks (s : Layout) (w : (certificate s).witness)
    (ε : Tensor R0) (he : ∀ u, 0 < ε u) :
    (affineCertificate s.chart s.centre s.tangents s.arity).conclusion.Mem (familyData s w.val) (.cons ε .nil) ∧
    (ProfileField.certificate (refC s) s.refMembers).conclusion.Mem (referenceData s w.val) (.cons ε .nil) := by
  let x : Tuple Tensor (Tests s) := .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))
  have pre : (certificate s).premise.Mem w.val x := by
    unfold Region.Mem; exact ⟨he,trivial⟩
  have h := w.property x pre
  simp only [certificate,Region.inter_mem] at h
  exact ⟨block_mem s scalarWidth _ w.val x _ ε rfl h.2.1,
    block_mem s (offRef s) _ w.val x _ ε rfl h.2.2.1⟩

/-- The shared shift witness certifies the entire affine family. -/
def familyWitness (s : Layout) (w : (certificate s).witness) :
    (affineCertificate s.chart s.centre s.tangents s.arity).witness := by
  refine ⟨familyData s w.val,?_⟩
  intro xs
  cases xs with | cons ε xs =>
  cases xs
  intro hp
  unfold Region.Mem at hp
  exact (profileBlocks s w ε hp.1).1

/-- The shared shift witness also certifies the independent reference field. -/
def referenceWitness (s : Layout) (w : (certificate s).witness) :
    (ProfileField.certificate (refC s) s.refMembers).witness := by
  refine ⟨referenceData s w.val,?_⟩
  intro xs
  cases xs with | cons ε xs =>
  cases xs
  intro hp
  unfold Region.Mem at hp
  exact (profileBlocks s w ε hp.1).2

/-- Both phase headers are projections of the packed shift witness. The family
and reference may have different knot counts and polynomial degree budgets. -/
def phaseWitnesses (s : Layout) (w : (certificate s).witness) :
    (StepPhase.certificate s.chart.stepCells s.chart.stepDegree).witness ×
    (StepPhase.certificate s.refChart.stepCells s.refChart.stepDegree).witness :=
  ⟨stepWitness (s.centre.chart s.chart) s.centre.members (centreWitness _ _ _ s.arity (familyWitness s w)),
    stepWitness (refC s) s.refMembers (referenceWitness s w)⟩

/-- The shared candidate determines the shape parameters of the family centre
and of the independent reference field. -/
def shapes (s : Layout) (w : (certificate s).witness) :
    Breakdown.CertCell.GivenShape.ShapeParams × Breakdown.CertCell.GivenShape.ShapeParams :=
  let centre := centreWitness _ _ _ s.arity (familyWitness s w)
  ⟨shapeParams (s.centre.chart s.chart) s.centre.members centre.val,
   shapeParams (refC s) s.refMembers (referenceWitness s w).val⟩

theorem shapes_valid (s : Layout) (w : (certificate s).witness) :
    Breakdown.CertCell.GivenShape.IsShapeParams (shapes s w).1 ∧
    Breakdown.CertCell.GivenShape.IsShapeParams (shapes s w).2 :=
  ⟨shapeParams_valid _ _ (centreWitness _ _ _ s.arity (familyWitness s w)),
   shapeParams_valid _ _ (referenceWitness s w)⟩

end
end AlpogeBuckmaster.Translation.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates Breakdown.CellReduction.Instantiation

/-- The decoded shape satisfies the paper's shape conditions, and both DSL
outputs agree with the value and scaled derivative of its radial phase. -/
def AgreesWithPaper (v : (certificate n d).witness) : Prop :=
  let S := decode n d v.val
  let L := chartLength (n:=n) (d:=d) v.val
  IsStepProfile S (edge n d v.val) ∧ ∀ s : ℝ, ∀ o : Coord [],
    let out := (evaluate n d).eval (.cons v.val (.cons (fun _ => s) .nil))
    out.get .here o = stepPhase L S s ∧ out.get (.next .here) o = 2*s*deriv (stepPhase L S) s

theorem agreesWithPaper (v : (certificate n d).witness) : AgreesWithPaper v :=
  ⟨isStepProfile v,fun s o => ⟨evaluate_stepPhase v s o,evaluate_scaledDerivative v s o⟩⟩

end AlpogeBuckmaster.Translation.StepPhase

namespace AlpogeBuckmaster.Translation.RowShift

/-- Both candidates for the paper's shape parameters are decoded from the
same packed input as the row certificate and shift inequalities. -/
theorem shape_parameters (s : Layout n) (w : (certificate s).witness) :
    let P := ShiftEnclosure.shapes s.shift (shiftWitness s w)
    Breakdown.CertCell.GivenShape.IsShapeParams P.1 ∧ Breakdown.CertCell.GivenShape.IsShapeParams P.2 :=
  ShiftEnclosure.shapes_valid s.shift (shiftWitness s w)

/-- The row/shift witness supplies the family and reference phases used in
the two profile blocks. Their layouts and polynomial budgets may differ. -/
theorem phase_profiles (s : Layout n) (w : (certificate s).witness) :
    let phases := ShiftEnclosure.phaseWitnesses s.shift (shiftWitness s w)
    StepPhase.AgreesWithPaper phases.1 ∧ StepPhase.AgreesWithPaper phases.2 := by
  intro phases
  exact ⟨StepPhase.agreesWithPaper phases.1,StepPhase.agreesWithPaper phases.2⟩

end AlpogeBuckmaster.Translation.RowShift
