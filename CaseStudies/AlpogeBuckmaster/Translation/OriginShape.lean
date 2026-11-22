import Translation.BasePhase
import Translation.StepShape
namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ShiftEnclosure Breakdown.CertCell.GivenShape Polynomial
noncomputable section

def originEdge (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) :=
  packedEntry w 0 (header c)

def originCoefficients (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) : Polynomial ℝ :=
  ∑ i : Fin (c.originDegree+1), monomial i.val (packedEntry w (header c+1) i.val)

/-- In the whole-chart branch the edge is one. Extend beyond it by the
endpoint value, which the physical chart approaches from below. -/
def originShape (whole : Bool) (e : ℝ) (Q : Polynomial ℝ) : OriginProfile :=
  if whole then ⟨1+X*Q,e,1+Q.eval 1⟩
  else
    let tail := 1+e^3*Q.eval 0
    ⟨C tail+(X-C e)^3*Q,e,tail⟩

attribute [local irreducible] Region.Mem in
theorem origin_edge_checks (c : Chart) (rs : List Member) (w : (certificate c rs).witness) :
    let e := originEdge c rs w.val
    0 < e ∧ e ≤ 1 ∧ (c.wholeOrigin = true → e = 1) := by
  intro e
  let data : Tuple Tensor [Data c rs] := .cons w.val .nil
  let v := (readAt (.here : Slot [Data c rs] _) (header c)).eval data
  have value (u : Coord []) : v u = e := readAt_eval _ _ data u
  have checks (ε : ℝ) (hε : 0 < ε) :
      0 < e ∧ 0 < (if c.wholeOrigin then ε-|1-e| else ε+1-e) := by
    let xs : Tuple Tensor [R0] := .cons (fun _ => ε) .nil
    have hp : (certificate c rs).premise.Mem w.val xs := by unfold Region.Mem; exact ⟨fun _ => hε,trivial⟩
    have h := w.property xs hp
    simp only [certificate,Region.inter_mem] at h
    have hh := h.1
    unfold Region.Mem at hh
    let o : Coord [] := fun i => Fin.elim0 i
    refine ⟨(hh.2.2.1 o).trans_eq (value o),?_⟩
    have upper := hh.2.2.2.1 o
    obtain ⟨n,d,k,g,whole⟩ := c
    cases whole
    · change 0 < ∑ u : Coord [], ∑ _ : Coord [], (ε+1-v u) at upper
      simpa [Coord,value] using upper
    · change 0 < ∑ u : Coord [], ∑ _ : Coord [], (ε-Real.sqrt ((1-v u)^2)) at upper
      simpa [Coord,value,Real.sqrt_sq_eq_abs] using upper
  refine ⟨(checks 1 zero_lt_one).1,?_⟩
  cases hw : c.wholeOrigin
  · refine ⟨?_,by simp⟩
    by_contra! h
    have hh := (checks (e-1) (by linarith)).2
    simp [hw] at hh
  · suffices e=1 by simp [this]
    by_contra h
    have hh := (checks |1-e| (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h)))).2
    simp [hw] at hh

theorem originShape_valid (whole : Bool) (e : ℝ) (Q : Polynomial ℝ)
    (hp : 0 < e) (hle : e ≤ 1) (hw : whole = true → e=1) :
    IsOriginProfile (originShape whole e Q) := by
  cases whole
  · refine ⟨hp,hle,?_,?_⟩
    · simp [originShape]; ring
    · intro _ o ho
      interval_cases o <;>
        simp [originShape,Function.iterate_succ_apply',derivative_mul,derivative_pow,derivative_sub]
  · refine ⟨hp,hle,by simp [originShape],?_⟩
    intro h
    exact False.elim ((not_lt_of_ge (hw rfl).ge) h)

/-- On the physical chart the paper's branch at the origin edge agrees
with evaluating the finite polynomial at the clamped coordinate. -/
theorem originShape_eval (whole : Bool) (e t : ℝ) (Q : Polynomial ℝ)
    (hw : whole = true → e=1) (ht : t ≤ 1) :
    (originShape whole e Q).eval t =
      if whole then 1+t*Q.eval t
      else 1+e^3*Q.eval 0+(min t e-e)^3*Q.eval (min t e) := by
  cases whole
  · by_cases h : t ≤ e
    · simp [OriginProfile.eval,originShape,h]
    · simp [OriginProfile.eval,originShape,h,min_eq_right (le_of_not_ge h)]
  · simp [OriginProfile.eval,originShape,hw rfl,ht]

def shapeParams (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) : ShapeParams where
  chartLength := StepPhase.chartLength (n:=c.stepCells) (d:=c.stepDegree) (stepData c rs w)
  azimuthOrder := ProfileKey.azimuthOrder
  radialPhase := decodedBasePhase c rs w
  origin := originShape c.wholeOrigin (originEdge c rs w) (originCoefficients c rs w)

/-- The four shape conditions follow from this field's finite header, even
when its list of symmetry representatives is empty. -/
theorem shapeParams_valid (c : Chart) (rs : List Member) (w : (certificate c rs).witness) :
    IsShapeParams (shapeParams c rs w.val) := by
  obtain ⟨hp,hle,hw⟩ := origin_edge_checks c rs w
  exact ⟨(StepPhase.knot_geometry (stepWitness c rs w)).1,by change 0 < (19 : ℕ); decide,
    decodedBasePhase_valid c rs w,originShape_valid _ _ _ hp hle hw⟩

end
end AlpogeBuckmaster.Translation.ProfileField
