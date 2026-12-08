import Certificate.CoefficientEnclosure
import Auxiliary.ModeCover

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode
open Breakdown (ModeWeights)
open Breakdown.CertCell (ModeCoefficients)
open ModeCover (scalarArgs)
noncomputable section

structure EpsPoint where
  member : ℝ
  weight : ℝ
  gradient : ℝ
  share1 : ℝ
  share2 : ℝ
  length : ℝ
  t0 : ℝ
  t1 : ℝ
  t2 : ℝ
  t3 : ℝ
  scale : ℝ
  speed : ℝ
  frame : ℝ
  frequency : ℝ
  inward : Fin 4 → ℝ
  outward : Fin 4 → ℝ

structure MuPoint where
  member : ℝ
  weight : ℝ
  gradient : ℝ
  share : ℝ
  t4 : ℝ
  eta : ℝ
  speed : ℝ
  frame : ℝ
  frequency : ℝ
  inwardW : ℝ
  inwardGrad : ℝ
  outwardW : ℝ
  outwardGrad : ℝ

structure EpsTerms where
  share : ℝ
  curlGain : ℝ
  curlLoss : ℝ
  strainLoss : ℝ
  velocityLoss : ℝ

structure MuTerms where
  strainLoss : ℝ
  velocityGain : ℝ
  velocityLoss : ℝ

def EpsPoint.args (e : EpsPoint) (sV sGV : ℝ) : Tuple Tensor EpsArgs :=
  scalarArgs [e.member,e.weight,e.gradient,e.share1,e.share2,e.length,e.t0,e.t1,e.t2,e.t3,
    e.scale,e.speed,e.frame,e.frequency,e.inward 0,e.inward 1,e.inward 2,e.inward 3,
    e.outward 0,e.outward 1,e.outward 2,e.outward 3,sV,sGV]

def MuPoint.args (m : MuPoint) (cμ hsum : ℝ) : Tuple Tensor MuArgs :=
  scalarArgs [m.member,m.weight,m.gradient,m.share,m.t4,m.eta,m.speed,m.frame,m.frequency,
    m.inwardW,m.inwardGrad,m.outwardW,m.outwardGrad,cμ,hsum]

def EpsTerms.args (a : EpsTerms) : Tuple Tensor [R0,R0,R0,R0,R0] :=
  scalarArgs [a.share,a.curlGain,a.curlLoss,a.strainLoss,a.velocityLoss]

def MuTerms.args (a : MuTerms) : Tuple Tensor [R0,R0,R0] :=
  scalarArgs [a.strainLoss,a.velocityGain,a.velocityLoss]

def EpsPoint.terms (e : EpsPoint) (sV sGV : ℝ) : EpsTerms where
  share := e.share1*e.member*ModeWeights.ind (0 < e.weight+e.gradient) +
    e.share2*ModeWeights.ind (0 < e.weight)*e.outward 0/e.scale
  curlGain := e.member * (e.weight*e.frequency - (e.weight*e.speed+e.gradient)^2/(4*e.share1) -
    e.weight^2*e.scale*e.inward 0/(4*e.share2) -
    e.weight*(|e.frame|+(1/2)*(1+e.t0)*sV+(1/2)*e.length*sGV +
      (1/2)*e.t1*e.inward 1+(1/2)*e.t2*e.inward 3+(1/2)*e.t3*e.inward 2))
  curlLoss := e.weight*e.outward 1/(2*e.t1)
  strainLoss := e.weight*(e.member*sV/(2*e.t0)+e.outward 2/(2*e.t3))
  velocityLoss := e.weight*(e.member*sGV/(2*e.length)+e.outward 3/(2*e.t2))

def MuPoint.terms (m : MuPoint) (cμ hsum : ℝ) : MuTerms where
  strainLoss := m.member*ModeWeights.ind (0 < m.weight+m.gradient)*m.share + m.weight*m.outwardW/(2*m.t4)
  velocityGain := m.member*((1-cμ)*m.weight*m.frequency -
    (m.weight*m.speed+m.gradient)^2/(4*m.share)-m.weight*|m.frame| -
      (1/2)*m.t4*m.weight*m.inwardW-(1/2)*m.eta*m.weight^2 -
      hsum*(hsum-m.inwardGrad)/(2*m.eta))
  velocityLoss := hsum*m.outwardGrad/(2*m.eta)

private theorem indicator (v : ℝ) : (v+|v|)/(v+|v|) = ModeWeights.ind (0 < v) := by
  by_cases h : 0 < v
  · have ne : v+|v| ≠ 0 := (add_pos_of_pos_of_nonneg h (abs_nonneg _)).ne'
    simp [ModeWeights.ind,h,div_self ne]
  · simp [ModeWeights.ind,h,abs_of_nonpos (le_of_not_gt h)]

private theorem sum0 (x : ℝ) : (∑ _ : Coord [], x) = x := by simp [Coord]

private def scalarSums : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => ∑ _ : Coord [], scalarSums n x

private theorem scalarSums_eq (n : ℕ) (x : ℝ) : scalarSums n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scalarSums,sum0,ih]

private def positiveRaw (x : ℝ) : ℝ :=
  (x+Real.sqrt (x^2))/(x+Real.sqrt (x^2))

private theorem positiveRaw_eq (x : ℝ) : positiveRaw x = ModeWeights.ind (0 < x) := by
  simpa only [positiveRaw,Real.sqrt_sq_eq_abs] using indicator x

set_option maxHeartbeats 800000 in
theorem epsProgram_eval (e : EpsPoint) (sV sGV : ℝ) :
    epsProgram.eval (e.args sV sGV) = (e.terms sV sGV).args := by
  let speedLoss := scalarSums 4 ((e.weight*e.speed+e.gradient)^2/(4*e.share1))
  let scaleLoss := scalarSums 4 (e.weight^2*e.scale*e.inward 0/(4*e.share2))
  let localLoss := scalarSums 5 (Real.sqrt (e.frame^2)+(1/2)*(1+e.t0)*sV+(1/2)*e.length*sGV)
  let harmonicLoss := scalarSums 6 ((1/2)*e.t1*e.inward 1+(1/2)*e.t2*e.inward 3+(1/2)*e.t3*e.inward 2)
  change scalarArgs [
    scalarSums 7 (e.share1*e.member*positiveRaw (e.weight+e.gradient) +
      e.share2*positiveRaw e.weight*e.outward 0/e.scale),
    scalarSums 7 (e.member * (e.weight*e.frequency-speedLoss-scaleLoss-e.weight*(localLoss+harmonicLoss))),
    scalarSums 3 (e.weight*e.outward 1/(2*e.t1)),
    scalarSums 6 (e.weight*(e.member*sV/(2*e.t0)+e.outward 2/(2*e.t3))),
    scalarSums 6 (e.weight*(e.member*sGV/(2*e.length)+e.outward 3/(2*e.t2)))] = _
  simp only [EpsPoint.terms,EpsTerms.args]
  congr 1
  simp only [speedLoss,scaleLoss,localLoss,harmonicLoss,scalarSums_eq,positiveRaw_eq,
    Real.sqrt_sq_eq_abs,List.cons.injEq,and_true,true_and]
  ring

theorem muProgram_eval (m : MuPoint) (cμ hsum : ℝ) :
    muProgram.eval (m.args cμ hsum) = (m.terms cμ hsum).args := by
  change scalarArgs [
    scalarSums 6 (m.member*positiveRaw (m.weight+m.gradient)*m.share + m.weight*m.outwardW/(2*m.t4)),
    scalarSums 13 (m.member*((1-cμ)*m.weight*m.frequency -
      (m.weight*m.speed+m.gradient)^2/(4*m.share)-m.weight*Real.sqrt (m.frame^2) -
        (1/2)*m.t4*m.weight*m.inwardW-(1/2)*m.eta*m.weight^2 -
        hsum*(hsum-m.inwardGrad)/(2*m.eta))),
    scalarSums 3 (hsum*m.outwardGrad/(2*m.eta))] = _
  simp only [MuPoint.terms,MuTerms.args]
  congr 1
  simp only [scalarSums_eq,positiveRaw_eq,Real.sqrt_sq_eq_abs]

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
