import Auxiliary.CoefficientEnclosure

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode
open Breakdown.CertCell (ModeCoefficients)
open ModeCover (scalarArgs)
noncomputable section

structure PointData (nE nM : ℕ) where
  eps : Fin nE → EpsPoint
  mu : Fin nM → MuPoint
  convD : ℝ
  convZ : ℝ
  hessD : ℝ
  hessZ : ℝ
  c : ℝ
  cμ : ℝ
  weight : ℝ
  supVort : ℝ
  supGradVort : ℝ
  harmonicSum : ℝ

private abbrev scalarIndex : Coord [] := fun i => Fin.elim0 i

private def EpsPoint.compute (p : EpsPoint) (sV sGV : ℝ) : EpsTerms :=
  let v := epsProgram.eval (p.args sV sGV)
  ⟨v.get .here scalarIndex,
    v.get (.next .here) scalarIndex,
    v.get (.next (.next .here)) scalarIndex,
    v.get (.next (.next (.next .here))) scalarIndex,
    v.get (.next (.next (.next (.next .here)))) scalarIndex⟩

private theorem EpsPoint.compute_eq (p : EpsPoint) (sV sGV : ℝ) :
    p.compute sV sGV = p.terms sV sGV := by
  unfold EpsPoint.compute
  dsimp only
  rw [epsProgram_eval]
  cases p.terms sV sGV
  rfl

private def MuPoint.compute (p : MuPoint) (cμ hsum : ℝ) : MuTerms :=
  let v := muProgram.eval (p.args cμ hsum)
  ⟨v.get .here scalarIndex,
    v.get (.next .here) scalarIndex,
    v.get (.next (.next .here)) scalarIndex⟩

private theorem MuPoint.compute_eq (p : MuPoint) (cμ hsum : ℝ) :
    p.compute cμ hsum = p.terms cμ hsum := by
  unfold MuPoint.compute
  dsimp only
  rw [muProgram_eval]
  cases p.terms cμ hsum
  rfl

private def PointData.combine (p : PointData nE nM) (e : Fin nE → EpsTerms)
    (m : Fin nM → MuTerms) : ModeCoefficients where
  hess := p.convD-p.c
  curlHess := 1-(∑ i, (e i).share)-p.convD
  curl := 1/4+(∑ i, (e i).curlGain)-(∑ i, (e i).curlLoss)-p.convZ
  strain := p.convZ-p.hessD-p.c*p.weight-(∑ i, (e i).strainLoss)-(∑ i, (m i).strainLoss)
  velocity := -p.hessZ-(∑ i, (e i).velocityLoss)+(∑ i, (m i).velocityGain)-(∑ i, (m i).velocityLoss)

def PointData.terms (p : PointData nE nM) : ModeCoefficients :=
  p.combine (fun i => (p.eps i).terms p.supVort p.supGradVort) (fun i => (p.mu i).terms p.cμ p.harmonicSum)

/-- Evaluate the finite piece programs and sum their results in paper order. -/
def PointData.coefficients (p : PointData nE nM) : ModeCoefficients :=
  p.combine (fun i => (p.eps i).compute p.supVort p.supGradVort) (fun i => (p.mu i).compute p.cμ p.harmonicSum)

theorem PointData.coefficients_eq (p : PointData nE nM) : p.coefficients = p.terms := by
  simp only [PointData.coefficients,PointData.terms,EpsPoint.compute_eq,MuPoint.compute_eq]

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
