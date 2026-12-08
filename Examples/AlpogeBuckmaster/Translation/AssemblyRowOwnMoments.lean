import Translation.EnergyLeafBasis
import Translation.RowDerivatives

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open EnergyLeaf MeasureTheory Polynomial
noncomputable section

def referenceRadial (K : CellBox) (i : ℕ) : Polynomial ℝ := refRPoly K ^ i
def referenceHeight (K : CellBox) (j : ℕ) : Polynomial ℝ := refZPoly K ^ j

def referenceRadialSlope (K : CellBox) (i : ℕ) : Polynomial ℝ :=
  C ((i : ℝ) * 2 / (K.r₂ - K.r₁)) * referenceRadial K (i - 1)

def referenceHeightSlope (K : CellBox) (j : ℕ) : Polynomial ℝ :=
  C ((j : ℝ) * 2 / (K.z₂ - K.z₁)) * referenceHeight K (j - 1)

@[simp] theorem referenceRadial_eval (K : CellBox) (i : ℕ) (r : ℝ) :
    (referenceRadial K i).eval r = K.refR r ^ i := by simp [referenceRadial]

@[simp] theorem referenceHeight_eval (K : CellBox) (j : ℕ) (z : ℝ) :
    (referenceHeight K j).eval z = K.refZ z ^ j := by simp [referenceHeight]

@[simp] theorem referenceRadialSlope_eval (K : CellBox) (i : ℕ) (r : ℝ) :
    (referenceRadialSlope K i).eval r = CellRows.powerSlope (K.refR r) (K.r₂ - K.r₁) i := by
  simp [referenceRadialSlope, CellRows.powerSlope]
  ring

@[simp] theorem referenceHeightSlope_eval (K : CellBox) (j : ℕ) (z : ℝ) :
    (referenceHeightSlope K j).eval z = CellRows.powerSlope (K.refZ z) (K.z₂ - K.z₁) j := by
  simp [referenceHeightSlope, CellRows.powerSlope]
  ring

/-- These moments also apply to a strip with an empty tangential interval. -/
def edgeMoment (a b : ℝ) (P : Polynomial ℝ) : ℝ :=
  if a ≤ b then polyMoment a b P else 0

private theorem edgeMoment_eq (a b : ℝ) (P : Polynomial ℝ) :
    edgeMoment a b P = ∫ r in Set.Icc a b, P.eval r := by
  by_cases h : a ≤ b
  · exact (ite_eq_left h).trans (integral_Icc_eval h P).symm
  · simp [edgeMoment, h]

def separatedMoment (r₁ r₂ z₁ z₂ : ℝ)
    (c : Fin (d+1) → Fin (d+1) → ℂ)
    (radial height : Fin (d+1) → Polynomial ℝ) : ℂ :=
  ∑ i, ∑ j, c i j * ((edgeMoment r₁ r₂ (radial i) * edgeMoment z₁ z₂ (height j) : ℝ) : ℂ)

theorem separatedMoment_eq (r₁ r₂ z₁ z₂ : ℝ)
    (c : Fin (d+1) → Fin (d+1) → ℂ)
    (radial height : Fin (d+1) → Polynomial ℝ) :
    separatedMoment r₁ r₂ z₁ z₂ c radial height =
      ∫ p in Set.Icc r₁ r₂ ×ˢ Set.Icc z₁ z₂,
        ∑ i, ∑ j, c i j * (((radial i).eval p.1 * (height j).eval p.2 : ℝ) : ℂ) := by
  let f (i j : Fin (d+1)) (p : ℝ × ℝ) : ℂ :=
    c i j * (((radial i).eval p.1 * (height j).eval p.2 : ℝ) : ℂ)
  have cf i j : Continuous (f i j) := by
    have cr := (radial i).continuous
    have cz := (height j).continuous
    unfold f
    fun_prop
  let s := Set.Icc r₁ r₂ ×ˢ Set.Icc z₁ z₂
  have compact : IsCompact s := isCompact_Icc.prod isCompact_Icc
  change _ = ∫ p in s, ∑ i, ∑ j, f i j p
  rw [integral_finsetSum _ (fun i _ =>
    (continuous_finsetSum _ fun j _ => cf i j).continuousOn.integrableOn_compact compact)]
  simp_rw [integral_finsetSum _ (fun j _ => (cf _ j).continuousOn.integrableOn_compact compact)]
  unfold separatedMoment
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold f s
  rw [integral_const_mul, integral_complex_ofReal, Measure.volume_eq_prod,
    setIntegral_prod_mul (radial i).eval (height j).eval _ _, edgeMoment_eq, edgeMoment_eq]

end
end AlpogeBuckmaster.Translation.AssemblyRows
