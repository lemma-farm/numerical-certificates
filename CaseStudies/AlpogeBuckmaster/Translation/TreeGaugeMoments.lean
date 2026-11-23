import Certificate.TreeGaugeMoments
import Translation.TreeGaugeKeys
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.TreeGauge
open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CellCert.CellCoordinates Breakdown.CellCert.CellFormula
open Breakdown.CellCert.CellCoordinates.MeshSkeletonInternal
noncomputable section

/-- The finitely many coefficients needed from a pressure key. The coefficient
function remains the one in the paper key, including its values at unused degrees. -/
structure PressureFace where
  radial : Bool
  level : ℝ
  low : ℝ
  high : ℝ
  testCoef : ℕ → ℕ → ℝ
  degree : ℕ

def PressureFace.key (p : PressureFace) : SkeletonKey :=
  .pressure 0 p.radial p.level p.low p.high p.testCoef p.degree

def PressureFace.ofKey : SkeletonKey → PressureFace
  | .pressure _ r l a b c d => ⟨r,l,a,b,c,d⟩
  | _ => ⟨false,0,0,0,fun _ _ => 0,0⟩

theorem PressureFace.ofKey_key (k : SkeletonKey) (h : pressureZero k = true) :
    (ofKey k).key = k := by
  obtain ⟨r,l,a,b,c,d,rfl⟩ := (pressureZero_iff k).mp h
  rfl

def PressureFace.anti (p : PressureFace) (extra : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p.degree+1),
    p.testCoef p.degree j * u^(j+extra) / (↑(j+extra) : ℝ)

private theorem integral_poly (p : PressureFace) (extra : ℕ) (a b : ℝ) :
    (∫ x in a..b, ∑ j ∈ Finset.range (p.degree+1), p.testCoef p.degree j * x^(j+extra)) =
      p.anti (extra+1) b - p.anti (extra+1) a := by
  rw [intervalIntegral.integral_finsetSum]
  · unfold PressureFace.anti
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul,integral_pow]
    push_cast
    simp only [Nat.add_assoc]
    ring
  · intro j _
    exact ((continuous_const.mul (continuous_id.pow (j+extra))).intervalIntegrable a b)

theorem PressureFace.unweighted (p : PressureFace) :
    (∫ x in p.low..p.high, (keySegment p.radial p.level p.low p.high p.testCoef).test p.degree x) =
      p.anti 1 p.high - p.anti 1 p.low := by
  simpa [FaceSegment.test,keySegment] using integral_poly p 0 p.low p.high

theorem PressureFace.weighted (p : PressureFace) (u : ℝ) :
    radialWeightIntegral ((keySegment p.radial p.level p.low p.high p.testCoef).test p.degree) u =
      p.anti 2 u := by
  have int := integral_poly p 1 0 u
  have integrand (x : ℝ) :
      x * (keySegment p.radial p.level p.low p.high p.testCoef).test p.degree x =
        ∑ j ∈ Finset.range (p.degree+1), p.testCoef p.degree j * x^(j+1) := by
    rw [FaceSegment.test,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [keySegment,pow_succ]
    ring
  have zero : p.anti 2 0 = 0 := by
    unfold PressureFace.anti
    apply Finset.sum_eq_zero
    intro j _
    rw [zero_pow (by omega),mul_zero,zero_div]
  unfold radialWeightIntegral
  simp only [integrand]
  simpa only [zero,sub_zero] using int

def PressureFace.top (p : PressureFace) : ℝ :=
  if p.radial then p.anti 1 p.high - p.anti 1 p.low else p.anti 2 p.high

def PressureFace.bottom (p : PressureFace) : ℝ :=
  if p.radial then 0 else p.anti 2 p.low

theorem PressureFace.unit_eq (p : PressureFace) :
    GaugeKey.unitMoment p.key = p.top - p.bottom := by
  cases h : p.radial
  · have lo := p.weighted p.low
    have hi := p.weighted p.high
    rw [h] at lo hi
    simp [PressureFace.key,GaugeKey.unitMoment,top,bottom,h,lo,hi]
  · have hi := p.unweighted
    rw [h] at hi
    simp [PressureFace.key,GaugeKey.unitMoment,top,bottom,h,hi]

theorem PressureFace.weight_eq (p : PressureFace) :
    GaugeKey.GaugeKeyValues.keyWeight p.key = p.top := by
  cases h : p.radial
  · have hi := p.weighted p.high
    rw [h] at hi
    simp [PressureFace.key,GaugeKey.GaugeKeyValues.keyWeight,top,h,hi]
  · have hi := p.unweighted
    rw [h] at hi
    simp [PressureFace.key,GaugeKey.GaugeKeyValues.keyWeight,top,h,hi]

/-- Endpoint directions are obtained from the same two primitive values as
the unit-cover and incidence checks. For radial faces the paper stores its
single end at the false address. -/
def PressureFace.direction (p : PressureFace) (G : GaugeKey.GaugeKeyValues) (ι : ℤ × ℤ)
    (c : Fin G.count) : ℝ :=
  if ι = G.classLabel c then
    G.endWeight c ι p.key (!p.radial) * p.top - G.endWeight c ι p.key false * p.bottom
  else 0

theorem PressureFace.direction_eq (p : PressureFace) (G : GaugeKey.GaugeKeyValues)
    (ι : ℤ × ℤ) (c : Fin G.count) :
    G.dirReal c ι p.key = p.direction G ι c := by
  cases h : p.radial
  · have lo := p.weighted p.low
    have hi := p.weighted p.high
    rw [h] at lo hi
    simp [PressureFace.key,GaugeKey.GaugeKeyValues.dirReal,direction,top,bottom,h,lo,hi]
  · have hi := p.unweighted
    rw [h] at hi
    simp [PressureFace.key,GaugeKey.GaugeKeyValues.dirReal,direction,top,bottom,h,hi]

end
end AlpogeBuckmaster.Translation.TreeGauge
