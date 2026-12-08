import Translation.ModeCover
import Translation.CoefficientEnclosureDerivatives

namespace AlpogeBuckmaster.Translation.ModeCover

open Breakdown.CertCell Breakdown.CertCell.TailBand
open CoefficientEnclosure (CoefficientsLE pointModeCoefficients)
noncomputable section

/-- Point sample inequalities use the same mixed coefficient on both sides. -/
def PointLE (a b : PointCoef) : Prop :=
  CoefficientsLE (pointModeCoefficients a) (pointModeCoefficients b) ∧ a.cross = b.cross

private theorem gain_nonneg (k r j : ℝ) : 0 ≤ max (k-j) 0 ^ 2 / r ^ 2 :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem PointLE.charged {a b : PointCoef} (le : PointLE a b) (ec : EntryCharges) (p : Plane) :
    PointLE (a.charged ec p) (b.charged ec p) := by
  obtain ⟨⟨h,cg,c,g,v⟩,x⟩ := le
  refine ⟨⟨h,cg,?_,?_,?_⟩,?_⟩
  · exact sub_le_sub_right (sub_le_sub_right c _) _
  · exact sub_le_sub_right (sub_le_sub_right g _) _
  · exact sub_le_sub_right (sub_le_sub_right v _) _
  · unfold PointCoef.charged PointCoef.withStretch
    rw [x]

private theorem PointLE.curlWithGain_le {a b : PointCoef} (h : PointLE a b) (k r : ℝ) :
    a.curlWithGain k r ≤ b.curlWithGain k r := by
  simp only [PointCoef.curlWithGain, mul_div_assoc]
  exact add_le_add h.1.2.2.1 (mul_le_mul_of_nonneg_right h.1.2.1 (gain_nonneg ..))

theorem PointLE.gradFloor_le {a b : PointCoef} (h : PointLE a b) (k r : ℝ) :
    a.gradFloor k r ≤ b.gradFloor k r := by
  simp only [PointCoef.gradFloor, mul_div_assoc]
  exact add_le_add (add_le_add h.1.2.2.2.1
    (mul_le_mul_of_nonneg_left (min_le_min (h.curlWithGain_le k r) le_rfl) (by norm_num)))
    (mul_le_mul_of_nonneg_right h.1.1 (gain_nonneg ..))

theorem PointLE.passesTest {a b : PointCoef} (h : PointLE a b) {k r shift : ℝ}
    (pass : a.PassesTest k r shift) : b.PassesTest k r shift := by
  have grad := sub_le_sub_right (h.gradFloor_le k r) shift
  have vel : a.velWithShift k r shift ≤ b.velWithShift k r shift :=
    add_le_add_left h.1.2.2.2.2 _
  have hg := pass.2.2.1.trans grad
  have hv := pass.2.2.2.1.trans vel
  refine ⟨pass.1.trans h.1.1,pass.2.1,hg,hv,?_⟩
  rw [← h.2]
  calc
    a.cross ^ 2 ≤ 4 * (a.gradFloor k r - shift) * a.velWithShift k r shift := pass.2.2.2.2
    _ ≤ 4 * (b.gradFloor k r - shift) * b.velWithShift k r shift := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul grad vel pass.2.2.2.1 hg) (by norm_num)

theorem PointLE.exterior {a b : PointCoef} (h : PointLE a b) (k : ℝ) (p : Plane) (g v c : ℝ)
    (pass : 0 ≤ a.hess ∧ g ≤ a.gradFloor k p.1 ∧
      planeRadius p^2*max (-a.vel) 0 ≤ v ∧ planeRadius p*a.cross ≤ c) :
    0 ≤ b.hess ∧ g ≤ b.gradFloor k p.1 ∧
      planeRadius p^2*max (-b.vel) 0 ≤ v ∧ planeRadius p*b.cross ≤ c := by
  refine ⟨pass.1.trans h.1.1,pass.2.1.trans (h.gradFloor_le k p.1),?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (max_le_max (neg_le_neg h.1.2.2.2.2) le_rfl)
      (sq_nonneg _)).trans pass.2.2.1
  · rw [← h.2]
    exact pass.2.2.2

end
end AlpogeBuckmaster.Translation.ModeCover
