import Certificate.WeightEnclosure
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode

def modeFrequency (period frame : Slot Γ R0) (i : Label) : Step Γ R0 :=
  ∑ᵀ over [period,frame] =>
    2 * Expr.pi * Expr.toReal (.integer i.1) / period + frame * Expr.toReal (.integer i.2)

def modeFrequencyRow (i : Label) : TensorMap [R0,R0] [R0] :=
  tensorMap [P,a] =>
    letTensor freq : R0 := modeFrequency P a i;
    yieldTensors [freq]

def modeFrequencyCheck (args : TensorMap (P :: T) [R0,R0]) (i : Label) : Region P T :=
  ⟨[[]],args.pipeMaps (modeFrequencyRow i)⟩

/-- The finite list of frequencies uses one period and one frame at the chosen parameter.
Strict positivity is equivalent to having a positive lower bound on the finite set. -/
def oneSidedCheck (args : TensorMap (P :: T) [R0,R0]) (modes : List Label) : Region P T :=
  (modes.map (modeFrequencyCheck args)).foldr Region.inter ⟨[],.ret .nil⟩

def projectFrequencyArgs (s : ShiftEnclosure.Layout) :
    TensorMap [ShiftEnclosure.Data s,Vec s.chart.parameters]
      [ShiftEnclosure.Data s,Vec s.chart.parameters] :=
  let retain : TensorMap [ShiftEnclosure.Data s,Vec s.chart.parameters] [ShiftEnclosure.Data s] :=
    tensorMap [w,_seed] => yieldTensors [w]
  TensorMap.pairMaps retain (ShiftEnclosure.projectSeed s)

/-- The mode frame and period program consumes the same checked parameter
projection as the shift enclosure. -/
def projectedFrequencyCheck (s : ShiftEnclosure.Layout)
    (args : TensorMap [ShiftEnclosure.Data s,Vec s.chart.parameters] [R0,R0])
    (modes : List Label) : Region (ShiftEnclosure.Data s) [Vec s.chart.parameters] :=
  oneSidedCheck ((projectFrequencyArgs s).pipeMaps args) modes

end AlpogeBuckmaster.Translation.WeightEnclosure
