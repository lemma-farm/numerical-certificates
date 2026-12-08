import Translation.ReducedJet
import Translation.OriginShape

namespace AlpogeBuckmaster.Translation.ReducedJet
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Polynomial Filter
open scoped Topology
noncomputable section

/-- Selected origin jet. The constant tail has no positive derivatives. -/
def originTrace (g : OriginProfile) (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ g.edge then (derivative^[n] g.poly).eval t else if n = 0 then g.tail else 0

theorem originTrace_zero (g : OriginProfile) (t : ℝ) : originTrace g 0 t = g.eval t := by
  simp [originTrace, OriginProfile.eval]

theorem originTrace_hasDerivAt (g : OriginProfile) (n : ℕ) (t : ℝ) (away : t ≠ g.edge) :
    HasDerivAt (originTrace g n) (originTrace g (n+1) t) t := by
  rcases lt_or_gt_of_ne away with lt | gt
  · simp only [originTrace, ite_eq_left lt.le, Function.iterate_succ_apply']
    apply ((derivative^[n] g.poly).hasDerivAt t).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds lt] with u hu
    exact ite_eq_left (show u < g.edge from hu).le
  · simp only [originTrace, ite_eq_right gt.not_ge, Nat.add_one_ne_zero, ite_false]
    apply (hasDerivAt_const t (if n=0 then g.tail else 0)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds gt] with u hu
    exact ite_eq_right (show g.edge < u from hu).not_ge

/-- The input jets are the ordinary decoded chart splines, the origin
polynomial, and the moved phase slopes on the same compact radial chart. -/
def decodedInputs (H K : JetSpline) (g : OriginProfile) (a : ℂ) (slope : ℕ → ℝ → ℝ)
    (t x : ℝ) : AtomValues
  | .radialCoordinate, 0, 0 => t
  | .radialCoordinate, 1, 0 => 1
  | .heightCoordinate, 0, 0 => x
  | .heightCoordinate, 0, 1 => 1
  | .slope, n, 0 => slope n t
  | .origin, n, 0 => originTrace g n t
  | .axisCoefficient, 0, 0 => a
  | .primary, i, j => JetSpline.mixedTrace H i j t x
  | .secondary, i, j => JetSpline.mixedTrace K i j t x
  | _, _, _ => 0

structure SmoothChart (H K : JetSpline) (g : OriginProfile) (t x : ℝ) : Prop where
  primary_t : t ∉ H.tAxis.breaks
  primary_x : x ∉ H.xAxis.breaks
  secondary_t : t ∉ K.tAxis.breaks
  secondary_x : x ∉ K.xAxis.breaks
  origin : t ≠ g.edge

theorem decodedInputs_follow (H K : JetSpline) (g : OriginProfile) (a : ℂ)
    (slope : ℕ → ℝ → ℝ) {t x : ℝ → ℝ} {u dt dx : ℝ}
    (dt' : HasDerivAt t dt u) (dx' : HasDerivAt x dx u)
    (smooth : SmoothChart H K g (t u) (x u))
    (f : Formula)
    (dslope : ∀ n, (Source.slope,n,0) ∈ f.atoms → HasDerivAt (slope n) (slope (n+1) (t u)) (t u)) :
    AtomsFollow f (fun v => decodedInputs H K g a slope (t v) (x v)) u dt dx := by
  intro s j k hk
  cases s with
  | primary =>
    exact JetSpline.mixedTrace_hasDerivAt H j k dt' dx' smooth.primary_t smooth.primary_x
  | secondary =>
    exact JetSpline.mixedTrace_hasDerivAt K j k dt' dx' smooth.secondary_t smooth.secondary_x
  | radialCoordinate =>
    rcases j with _ | _ | j <;> cases k <;>
      simp only [decodedInputs, mul_zero, mul_one, add_zero, zero_add]
    · exact dt'.ofReal_comp
    all_goals exact hasDerivAt_const _ _
  | heightCoordinate =>
    cases j <;> rcases k with _ | _ | k <;>
      simp only [decodedInputs, mul_zero, mul_one, add_zero, zero_add]
    · exact dx'.ofReal_comp
    all_goals exact hasDerivAt_const _ _
  | axisCoefficient =>
    cases j <;> cases k <;> simp only [decodedInputs, mul_zero, add_zero] <;>
      exact hasDerivAt_const _ _
  | slope =>
    cases k with
    | zero =>
      have d := (dslope j hk).comp u dt'
      simpa only [decodedInputs, mul_zero, add_zero, Complex.ofReal_mul, mul_comm, Function.comp_apply] using! d.ofReal_comp
    | succ k =>
      simp only [decodedInputs, mul_zero, add_zero]
      exact hasDerivAt_const _ _
  | origin =>
    cases k with
    | zero =>
      have d := (originTrace_hasDerivAt g j (t u) smooth.origin).comp u dt'
      simpa only [decodedInputs, mul_zero, add_zero, Complex.ofReal_mul, mul_comm, Function.comp_apply] using! d.ofReal_comp
    | succ k =>
      simp only [decodedInputs, mul_zero, add_zero]
      exact hasDerivAt_const _ _

theorem decoded_hasDerivAt (H K : JetSpline) (g : OriginProfile) (a : ℂ)
    (slope : ℕ → ℝ → ℝ) {t x : ℝ → ℝ} {u dt dx : ℝ}
    (dt' : HasDerivAt t dt u) (dx' : HasDerivAt x dx u)
    (smooth : SmoothChart H K g (t u) (x u)) (f : Formula)
    (dslope : ∀ n, (Source.slope,n,0) ∈ f.atoms → HasDerivAt (slope n) (slope (n+1) (t u)) (t u)) :
    let v := decodedInputs H K g a slope (t u) (x u)
    HasDerivAt (fun z => f.value (decodedInputs H K g a slope (t z) (x z)))
      ((dt:ℂ)*(f.partial .radial).value v+(dx:ℂ)*(f.partial .height).value v) u :=
  f.hasDerivAt_value _ _ _ _ (decodedInputs_follow H K g a slope dt' dx' smooth f dslope)

end
end AlpogeBuckmaster.Translation.ReducedJet
