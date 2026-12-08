import Translation.MovedSlopeJet
import Translation.MovedSlopeSmooth

namespace AlpogeBuckmaster.Translation.ReducedJet
open NumericalCertificates RealNode ProfileField
open Breakdown.CertCell.GivenShape Filter
open scoped Topology
noncomputable section

def slopeAt (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) (q : Tensor (Vec c.parameters))
    (j : ℤ) (i : ℕ) (t : ℝ) : ℝ :=
  if hi : i < 3 then movedChartSlope c rs w q j ⟨i,hi⟩ t else 0

theorem slopeAt_zero (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (j : ℤ) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    slopeAt c rs w.val q j 0 t = (j : ℝ)*phaseSlope (movedShapeParams c rs w.val q) t :=
  movedChartSlope_eq c rs w q j ht

theorem slopeAt_contDiffAt (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (j : ℤ) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    ContDiffAt ℝ 2 (slopeAt c rs w.val q j 0) t :=
  movedChartSlope_contDiffAt c rs w q j ht

theorem slopeAt_hasDerivAt (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (j : ℤ) (i : ℕ) (hi : i ≤ 1)
    (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (slopeAt c rs w.val q j i) (slopeAt c rs w.val q j (i+1) t) t := by
  interval_cases i
  · have d := movedChartSlope_hasDerivAt c rs w q j ht
    apply d.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact slopeAt_zero c rs w q j u hu
  · have d := movedChartSlope_deriv_hasDerivAt c rs w q j ht
    apply d.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (movedChartSlope_hasDerivAt c rs w q j hu).deriv.symm

end
end AlpogeBuckmaster.Translation.ReducedJet
