import Certificate.CoefficientEnclosureInputs
import Auxiliary.CoefficientEnclosurePoint
import Translation.ModeCoverLabels

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ModeCoverLabels ModeCover
open Breakdown Breakdown.PieceWeights Breakdown.CertCell.TailBand
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

def EpsPoint.physicalPacket (e : EpsPoint) : Tuple Tensor (List.replicate 11 R0) :=
  scalarArgs [e.weight,e.gradient,e.share1,e.share2,e.length,e.t0,e.t1,e.t2,e.t3,e.scale,e.speed]

def EpsPoint.interactionPacket (e : EpsPoint) : Tuple Tensor EpsInteraction :=
  scalarArgs [e.member,e.frequency,e.inward 0,e.inward 1,e.inward 2,e.inward 3,
    e.outward 0,e.outward 1,e.outward 2,e.outward 3]

def MuPoint.physicalPacket (m : MuPoint) : Tuple Tensor (List.replicate 6 R0) :=
  scalarArgs [m.weight,m.gradient,m.share,m.t4,m.eta,m.speed]

def MuPoint.interactionPacket (m : MuPoint) : Tuple Tensor MuInteraction :=
  scalarArgs [m.member,m.frequency,m.inwardW,m.inwardGrad,m.outwardW,m.outwardGrad]

theorem epsPacket_eval (p : EpsPoint) (sV sGV : ℝ) :
    epsPacket.eval (p.physicalPacket.append ((scalarArgs [p.frame]).append
      (p.interactionPacket.append (scalarArgs [sV,sGV])))) = p.args sV sGV := rfl

theorem muPacket_eval (p : MuPoint) (cμ hsum : ℝ) :
    muPacket.eval (p.physicalPacket.append ((scalarArgs [p.frame]).append
      (p.interactionPacket.append (scalarArgs [cμ,hsum])))) = p.args cμ hsum := rfl

theorem frequencyMagnitude_eval (ξ : Label) (period frame : ℝ) :
    (frequencyMagnitude ξ).eval (scalarArgs [period,frame]) =
      scalarArgs [|frameFreq period frame ξ|] := by
  have div {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (x y : Expr V .real) :
      (x/y).eval env = (x.eval env : ℝ) / y.eval env := rfl
  change _ = Tuple.cons (F := Tensor) (a := R0) (fun _ => |frameFreq period frame ξ|) .nil
  simp only [frequencyMagnitude, ModeCoverLabels.frequency, scalarArgs, withInputs, inputRefs,
    liftRefs, withBound, withVars, scalarSlot, TensorMap.eval, Step.eval, selectTensors, sumPositions,
    lookup, Tuple.get, div, Expr.eval_magnitude_real, Expr.eval]
  simp [frameFreq,Coord]

theorem epsWithFrequency_eval (p : EpsPoint) :
    epsWithFrequency.eval (scalarArgs [p.member,p.inward 0,p.inward 1,p.inward 2,p.inward 3,
      p.outward 0,p.outward 1,p.outward 2,p.outward 3,p.frequency]) = p.interactionPacket := rfl

theorem muWithFrequency_eval (p : MuPoint) :
    muWithFrequency.eval (scalarArgs [p.member,p.inwardW,p.inwardGrad,p.outwardW,p.outwardGrad,p.frequency]) =
      p.interactionPacket := rfl

theorem epsSetInteraction_eval (member : Bool) (freq : ℝ) (i o : Fin 4 → ℝ) :
    (epsSetInteraction member).eval (scalarArgs [freq,i 0,i 1,i 2,i 3,o 0,o 1,o 2,o 3]) =
      scalarArgs [bit member,freq,i 0,i 1,i 2,i 3,o 0,o 1,o 2,o 3] := by
  cases member <;> rfl

theorem muSetInteraction_eval (member : Bool) (freq i oW oG : ℝ) :
    (muSetInteraction member).eval (scalarArgs [freq,i,oW,oG]) =
      scalarArgs [bit member,freq,i,0,oW,oG] := by
  cases member <;> rfl

theorem coefficientGlobalPacket_eval (p : PointData e m) :
    coefficientGlobalPacket.eval (scalarArgs [p.convD,p.convZ,p.hessD,p.hessZ,p.c,p.cμ,
      p.supVort,p.supGradVort,p.weight]) =
      scalarArgs [p.convD,p.convZ,p.hessD,p.hessZ,p.c,p.weight] := rfl

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
