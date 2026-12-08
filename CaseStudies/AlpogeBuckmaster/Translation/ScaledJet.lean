import Auxiliary.ScaledJetAxis

namespace AlpogeBuckmaster.Translation.ScaledJet
open NumericalCertificates RealNode JetSpline Breakdown.CertCell.GivenShape
noncomputable section

/-- Static dimensions recording precisely the paper's support on one axis. -/
structure AxisLayout (a : Axis) (A : ScaledJetAxis) : Prop where
  length : A.breaks.length = a.cells+1
  depth : A.depth = a.depth
  bubbles : A.bubbleCount = a.bubbles

private theorem base_eq (a : Axis) (A : ScaledJetAxis) (h : AxisLayout a A) :
    A.base = a.decode (knotValues a A) 0 := by
  have knots : A.breaks = List.ofFn (fun i : Fin (a.cells+1) => vectorEntry (knotValues a A) (0+i.val)) := by
    apply List.ext_getElem (by simp [h.length])
    intro j hj hj'
    rw [List.getElem_ofFn, Nat.zero_add, vectorEntry, dite_eq_left (by simpa [h.length] using hj)]
    exact (List.getD_eq_getElem _ _ hj).symm
  simp only [ScaledJetAxis.base, Axis.decode, h.depth, h.bubbles, JetAxis.mk.injEq, and_true]
  exact knots

private theorem sum_dofs {M : Type} [AddCommMonoid M] (a : Axis) (A : ScaledJetAxis) (h : AxisLayout a A)
    (f : JetDof → M) : (∑ d ∈ A.base.dofs, f d) = ∑ d : a.Dof, f (a.paperDof d) := by
  rw [base_eq a A h]
  exact sum_paperDof a (knotValues a A) 0 f

def coefficientValues (t x : Axis) (H : ScaledJetSpline) : Tensor (Coefficients t x) :=
  fun u => H.coef (t.paperDof (t.address.symm (u 0))) (x.paperDof (x.address.symm (u 1)))

/-- Supply the finite checker from the paper's lists and scaled coefficient
function. Knot and normalization defaults agree with `ScaledJetAxis.convert`. -/
def inputs (t x : Axis) (H : ScaledJetSpline) : Tuple Tensor (Input t x) :=
  .cons (knotValues t H.tAxis) (.cons (scaleValues t H.tAxis) (.cons (bubbleValues t H.tAxis)
    (.cons (knotValues x H.xAxis) (.cons (scaleValues x H.xAxis) (.cons (bubbleValues x H.xAxis)
      (.cons (coefficientValues t x H) .nil))))))

private theorem indicator_complex (i j : Fin n) : (indicator i.val j.val : ℂ) = if i=j then 1 else 0 := by
  rw [indicator_fin]
  split <;> simp

theorem contract_eval (t x : Axis) (T : Tensor (Mat t.width t.width)) (X : Tensor (Mat x.width x.width))
    (c : Tensor (Coefficients t x)) (r : Fin t.width) (s : Fin x.width) :
    ((contract t x).eval (.cons T (.cons X (.cons c .nil)))).get .here (pairCoord r s) =
      ∑ i : Fin t.width, ∑ j : Fin x.width,
        (T (pairCoord r i) : ℂ) * (X (pairCoord s j) : ℂ) * c (pairCoord i j) := by
  change (∑ u : Coord [t.width,x.width], ∑ v : Coord [t.width,t.width], ∑ w : Coord [x.width,x.width],
    ((T v * X w : ℝ) : ℂ) * c u * (indicator r.val (v 0).val : ℂ) * (indicator (u 0).val (v 1).val : ℂ) *
      (indicator s.val (w 0).val : ℂ) * (indicator (u 1).val (w 1).val : ℂ)) = _
  simp_rw [sumMatrix]
  change (∑ i : Fin t.width, ∑ j : Fin x.width, ∑ a : Fin t.width, ∑ b : Fin t.width,
    ∑ d : Fin x.width, ∑ e : Fin x.width,
      ((T (pairCoord a b) * X (pairCoord d e) : ℝ) : ℂ) * c (pairCoord i j) *
        (indicator r.val a.val : ℂ) * (indicator i.val b.val : ℂ) *
        (indicator s.val d.val : ℂ) * (indicator j.val e.val : ℂ)) = _
  simp [indicator_complex, mul_ite]

private theorem convert_eval (t x : Axis) (H : ScaledJetSpline) (i : Fin t.width) (j : Fin x.width) :
    ((convert t x).eval (inputs t x H)).get .here (pairCoord i j) =
      ∑ p : Fin t.width, ∑ q : Fin x.width,
        (axisMatrix t H.tAxis (pairCoord i p) : ℂ) * (axisMatrix x H.xAxis (pairCoord j q) : ℂ) *
          coefficientValues t x H (pairCoord p q) := by
  unfold convert
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  exact contract_eval t x (axisMatrix t H.tAxis) (axisMatrix x H.xAxis) (coefficientValues t x H) i j

/-- The emitted contraction agrees with `ScaledJetSpline.toJet` on the
paper's valid degrees of freedom. Only the static layout is required. -/
theorem convert_toJet (t x : Axis) (H : ScaledJetSpline)
    (ht : AxisLayout t H.tAxis) (hx : AxisLayout x H.xAxis) (d : t.Dof) (e : x.Dof) :
    ((convert t x).eval (inputs t x H)).get .here (pairCoord (t.address d) (x.address e)) =
      H.toJet.coef (t.paperDof d) (x.paperDof e) := by
  rw [convert_eval, ← t.address.sum_comp]
  simp_rw [← x.address.sum_comp]
  change _ = ∑ p ∈ H.tAxis.base.dofs, ∑ q ∈ H.xAxis.base.dofs,
    H.tAxis.convert (t.paperDof d) p * H.xAxis.convert (x.paperDof e) q * H.coef p q
  rw [sum_dofs t H.tAxis ht]
  simp_rw [sum_dofs x H.xAxis hx, axisMatrix_eval t H.tAxis ht.depth, axisMatrix_eval x H.xAxis hx.depth]
  have read (p : t.Dof) (q : x.Dof) :
      coefficientValues t x H (pairCoord (t.address p) (x.address q)) = H.coef (t.paperDof p) (x.paperDof q) := by
    change H.coef (t.paperDof (t.address.symm (t.address p))) (x.paperDof (x.address.symm (x.address q))) = _
    simp only [Equiv.symm_apply_apply]
  simp only [read]

end
end AlpogeBuckmaster.Translation.ScaledJet
