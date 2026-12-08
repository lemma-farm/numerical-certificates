import Translation.CoefficientEnclosure
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.TailBand
open private PointData.combine from Auxiliary.CoefficientEnclosurePoint
noncomputable section

/-- Norm bounds for the very same scalar fields supplying the piece values. -/
structure DerivativeSamples (nE nM : ℕ) where
  eps : Fin nE → ℝ
  mu : Fin nM → ℝ
  convD : ℝ
  convZ : ℝ

def PointData.withDerivativeSamples (p : PointData nE nM) (d : DerivativeSamples nE nM) :
    PointData nE nM :=
  { p with
    eps := fun i => { p.eps i with gradient := d.eps i }
    mu := fun i => { p.mu i with gradient := d.mu i }
    hessD := d.convD
    hessZ := d.convZ }

structure DerivativeBounds (p : PointData nE nM) (d : DerivativeSamples nE nM) : Prop where
  eps : ∀ i, (p.eps i).gradient ≤ d.eps i
  mu : ∀ i, (p.mu i).gradient ≤ d.mu i
  convD : p.hessD ≤ d.convD
  convZ : p.hessZ ≤ d.convZ

/-- The signs needed by the squared losses and the one-sided share indicators. -/
structure PositivePieceData (p : PointData nE nM) : Prop where
  eps : ∀ i, 0 ≤ (p.eps i).member ∧ 0 ≤ (p.eps i).weight ∧ 0 ≤ (p.eps i).gradient ∧
    0 ≤ (p.eps i).speed ∧ 0 ≤ (p.eps i).share1
  mu : ∀ i, 0 ≤ (p.mu i).member ∧ 0 ≤ (p.mu i).weight ∧ 0 ≤ (p.mu i).gradient ∧
    0 ≤ (p.mu i).speed ∧ 0 ≤ (p.mu i).share

def CoefficientsLE (a b : ModeCoefficients) : Prop :=
  a.hess ≤ b.hess ∧ a.curlHess ≤ b.curlHess ∧ a.curl ≤ b.curl ∧ a.strain ≤ b.strain ∧ a.velocity ≤ b.velocity

theorem CoefficientsLE.trans {a b c : ModeCoefficients}
    (ab : CoefficientsLE a b) (bc : CoefficientsLE b c) : CoefficientsLE a c :=
  ⟨ab.1.trans bc.1,ab.2.1.trans bc.2.1,ab.2.2.1.trans bc.2.2.1,
    ab.2.2.2.1.trans bc.2.2.2.1,ab.2.2.2.2.trans bc.2.2.2.2⟩

theorem CoefficientsLE.refl (a : ModeCoefficients) : CoefficientsLE a a :=
  ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

def pointModeCoefficients (p : PointCoef) : ModeCoefficients :=
  ⟨p.hess,p.curlGrad,p.curl,p.grad,p.vel⟩

private theorem ind_mono {x y : ℝ} (h : x ≤ y) :
    ModeWeights.ind (0 < x) ≤ ModeWeights.ind (0 < y) := by
  by_cases hx : 0 < x
  · simp [ModeWeights.ind,hx,hx.trans_le h]
  · by_cases hy : 0 < y <;> simp [ModeWeights.ind,hx,hy]

private theorem squareLoss_mono {w s g g' a : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (hg : 0 ≤ g)
    (h : g ≤ g') (ha : 0 ≤ a) :
    (w*s+g)^2/(4*a) ≤ (w*s+g')^2/(4*a) := by
  have h₀ : 0 ≤ w*s+g := add_nonneg (mul_nonneg hw hs) hg
  have h₁ : 0 ≤ w*s+g' := h₀.trans (add_le_add_right h _)
  exact div_le_div_of_nonneg_right ((sq_le_sq₀ h₀ h₁).2 (add_le_add_right h _))
    (mul_nonneg (by norm_num) ha)

private theorem epsTerms_order (e : EpsPoint) (g sV sGV : ℝ) (h : e.gradient ≤ g)
    (pos : 0 ≤ e.member ∧ 0 ≤ e.weight ∧ 0 ≤ e.gradient ∧ 0 ≤ e.speed ∧ 0 ≤ e.share1) :
    let orig := e.terms sV sGV
    let high := ({ e with gradient := g } : EpsPoint).terms sV sGV
    orig.share ≤ high.share ∧ high.curlGain ≤ orig.curlGain := by
  obtain ⟨hm,hw,hg,hs,ha⟩ := pos
  have hi := ind_mono (add_le_add_right h e.weight)
  have hp := squareLoss_mono hw hs hg h ha
  simp only [EpsPoint.terms]
  constructor
  · exact add_le_add_left (mul_le_mul_of_nonneg_left hi (mul_nonneg ha hm)) _
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (sub_le_sub_right (sub_le_sub_left hp _) _) _) hm

private theorem muTerms_order (m : MuPoint) (g cμ hsum : ℝ) (h : m.gradient ≤ g)
    (pos : 0 ≤ m.member ∧ 0 ≤ m.weight ∧ 0 ≤ m.gradient ∧ 0 ≤ m.speed ∧ 0 ≤ m.share) :
    let orig := m.terms cμ hsum
    let high := ({ m with gradient := g } : MuPoint).terms cμ hsum
    orig.strainLoss ≤ high.strainLoss ∧ high.velocityGain ≤ orig.velocityGain := by
  obtain ⟨hm,hw,hg,hs,ha⟩ := pos
  have hi := ind_mono (add_le_add_right h m.weight)
  have hp := squareLoss_mono hw hs hg h ha
  simp only [MuPoint.terms]
  constructor
  · exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hm) ha) _
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (sub_le_sub_right (sub_le_sub_right
      (sub_le_sub_right (sub_le_sub_left hp _) _) _) _) _) hm

/-- Substituting upper derivative norms lowers all five coefficients. This
checks the signs of the share indicators and squared speed penalties. -/
theorem PointData.coefficients_derivative_lower (p : PointData nE nM)
    (d : DerivativeSamples nE nM) (positive : PositivePieceData p) (upper : DerivativeBounds p d) :
    CoefficientsLE (p.withDerivativeSamples d).coefficients p.coefficients := by
  let ref := p
  let new := p.withDerivativeSamples d
  have eps (i : Fin nE) := epsTerms_order (p.eps i) (d.eps i) p.supVort p.supGradVort
    (upper.eps i) (positive.eps i)
  have mu (i : Fin nM) := muTerms_order (p.mu i) (d.mu i) p.cμ p.harmonicSum
    (upper.mu i) (positive.mu i)
  have eShare : (∑ i, ((ref.eps i).terms ref.supVort ref.supGradVort).share) ≤
      (∑ i, ((new.eps i).terms new.supVort new.supGradVort).share) :=
    Finset.sum_le_sum fun i _ => (eps i).1
  have eGain : (∑ i, ((new.eps i).terms new.supVort new.supGradVort).curlGain) ≤
      (∑ i, ((ref.eps i).terms ref.supVort ref.supGradVort).curlGain) :=
    Finset.sum_le_sum fun i _ => (eps i).2
  have mLoss : (∑ i, ((ref.mu i).terms ref.cμ ref.harmonicSum).strainLoss) ≤
      (∑ i, ((new.mu i).terms new.cμ new.harmonicSum).strainLoss) :=
    Finset.sum_le_sum fun i _ => (mu i).1
  have mGain : (∑ i, ((new.mu i).terms new.cμ new.harmonicSum).velocityGain) ≤
      (∑ i, ((ref.mu i).terms ref.cμ ref.harmonicSum).velocityGain) :=
    Finset.sum_le_sum fun i _ => (mu i).2
  rw [PointData.coefficients_eq,PointData.coefficients_eq]
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · exact sub_le_sub_right (sub_le_sub_left eShare _) _
  · exact sub_le_sub_right (sub_le_sub_right (add_le_add_right eGain _) _) _
  · exact sub_le_sub (sub_le_sub_right (sub_le_sub_right (sub_le_sub_left upper.convD _) _) _) mLoss
  · exact sub_le_sub_right (add_le_add (sub_le_sub_right (neg_le_neg upper.convZ) _) mGain) _

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
