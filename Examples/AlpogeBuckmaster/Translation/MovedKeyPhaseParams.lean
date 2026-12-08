import Translation.OriginShape
import Translation.StepProfile

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ShiftEnclosure
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
noncomputable section

/-- The rates stored after the two logarithmic phase parameters. -/
def decodedPhaseRate (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) : Fin c.parameters → ℝ :=
  fun i => packedEntry w ((StepPhase.Data c.stepCells c.stepDegree).shape.head!+2) i.val

/-- The paper's moved shape at the query parameters. The motion changes the
radial phase by the rate pairing times the decoded step phase. -/
def movedShapeParams (c : Chart) (rs : List Member) (w : Tensor (Data c rs))
    (q : Tensor (Vec c.parameters)) : ShapeParams :=
  movedParams (shapeParams c rs w)
    (stepPhase (shapeParams c rs w).chartLength (StepPhase.decode c.stepCells c.stepDegree (stepData c rs w)))
    (phaseRate (decodedPhaseRate c rs w) (fun i => q (vecCoord i)))

end
end AlpogeBuckmaster.Translation.ProfileField
