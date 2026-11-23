import Translation.FirstJet
import NumericalCertificates.Auxiliary.CountedPieces
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape Polynomial
open Breakdown.CellCert.GivenFields (cellIndex tDeriv xDeriv)
noncomputable section
/-- The derivative over ℝ of the globally selected complex basis equals the
physical polynomial derivative, also at the joins and on the end extensions. -/
theorem hasDerivAt_dof (A : JetAxis) (q : JetDof) (depth : 2 ≤ A.depth)
    (sorted : A.breaks.Pairwise (· < ·)) (z : ℝ) :
    HasDerivAt (fun u : ℝ => (A.dofPoly (cellIndex A.breaks u) q).eval (u : ℂ))
      ((derivative (A.dofPoly (cellIndex A.breaks z) q)).eval (z : ℂ)) z := by
  let bs := (A.breaks.drop 1).dropLast
  have sub : List.Sublist bs A.breaks := (List.dropLast_sublist _).trans (List.drop_sublist _ _)
  apply hasDerivAt_counted_piece bs (sorted.sublist sub)
    (fun i u => (A.dofPoly i q).eval (u : ℂ))
    (fun i u => (derivative (A.dofPoly i q)).eval (u : ℂ))
  · intro i _ u
    exact ((A.dofPoly i q).hasDerivAt (u : ℂ)).comp_ofReal
  · intro i hi
    have bound : i+2 < A.breaks.length := by
      simp only [bs, List.length_dropLast, List.length_drop] at hi
      omega
    have gap (j : ℕ) (hj : j+1 < A.breaks.length) :
        A.breaks.getD j 0 ≠ A.breaks.getD (j+1) 0 := by
      have hj' : j < A.breaks.length := by omega
      rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj]
      exact (List.pairwise_iff_getElem.mp sorted j (j+1) hj' hj (by omega)).ne
    have knot : bs[i] = A.breaks.getD (i+1) 0 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [bs, List.getElem_dropLast, List.getElem_drop, Nat.add_comm 1 i]
    rw [knot]
    exact ⟨dofPoly_join A i q 0 depth (gap i (by omega)) (gap (i+1) bound),
      dofPoly_join A i q 1 depth (gap i (by omega)) (gap (i+1) bound)⟩

/-- Along either chart direction, the derivative of the paper's assembled
spline is its selected cell derivative. This also holds at knots and outside
the chart, where the paper continues the first or last polynomial. -/
theorem evalHalf_hasDerivAt (t x : Axis) (ht : 1 ≤ t.order) (hx : 1 ≤ x.order)
    (w : (mesh t x).witness) (r z : ℝ) :
    let H := decode t x w.val
    let P := H.toSpline.piece (cellIndex H.tAxis.breaks r) (cellIndex H.xAxis.breaks z)
    HasDerivAt (fun u : ℝ => H.toSpline.evalHalf u z)
      (MvPolynomial.eval ![(r : ℂ),(z : ℂ)] (MvPolynomial.pderiv 0 P)) r ∧
    HasDerivAt (fun v : ℝ => H.toSpline.evalHalf r v)
      (MvPolynomial.eval ![(r : ℂ),(z : ℂ)] (MvPolynomial.pderiv 1 P)) z := by
  intro H P
  obtain ⟨tmesh,xmesh⟩ := decoded_axes t x w
  have tTrace (p : JetDof) := hasDerivAt_dof H.tAxis p (show 2 ≤ t.order+1 by omega) tmesh.sorted r
  have xTrace (q : JetDof) := hasDerivAt_dof H.xAxis q (show 2 ≤ x.order+1 by omega) xmesh.sorted z
  let T (p : JetDof) (u : ℝ) := (H.tAxis.dofPoly (cellIndex H.tAxis.breaks u) p).eval (u : ℂ)
  let Xv (q : JetDof) (v : ℝ) := (H.xAxis.dofPoly (cellIndex H.xAxis.breaks v) q).eval (v : ℂ)
  have expand (u v : ℝ) : H.toSpline.evalHalf u v =
      ∑ p ∈ H.tAxis.dofs, ∑ q ∈ H.xAxis.dofs, H.coef p q * T p u * Xv q v :=
    decoded_piece_eval t x w.val _ _ u v
  constructor
  · change HasDerivAt _ (MvPolynomial.eval _ (xDeriv 0 (tDeriv 1 P))) _
    simp_rw [expand, P, piece_mixed_eval]
    apply HasDerivAt.fun_sum
    intro p _
    apply HasDerivAt.fun_sum
    intro q _
    exact ((tTrace p).const_mul (H.coef p q)).mul_const (Xv q z)
  · change HasDerivAt _ (MvPolynomial.eval _ (xDeriv 1 (tDeriv 0 P))) _
    simp_rw [expand, P, piece_mixed_eval]
    apply HasDerivAt.fun_sum
    intro p _
    apply HasDerivAt.fun_sum
    intro q _
    exact (xTrace q).const_mul (H.coef p q * T p r)

/-- The second and third profile outputs are the ordinary derivatives over ℝ
of the very same function returned by the first output on the closed chart. -/
theorem firstJet_partials (t x : Axis) (ht : 1 ≤ t.order) (hx : 1 ≤ x.order)
    (w : (mesh t x).witness) (r z : ℝ) (rt : r ∈ Set.Icc 0 1) (zx : z ∈ Set.Icc (-1) 1) :
    let S := (decode t x w.val).toSpline
    let out := ((firstJet t x ht hx).eval (.cons w.val (.cons (fun _ => r)
      (.cons (fun _ => z) .nil)))).get .here
    out (vecCoord 0) = S.evalHalf r z ∧
      out (vecCoord 1) = deriv (fun u : ℝ => S.evalHalf u z) r ∧
      out (vecCoord 2) = deriv (fun v : ℝ => S.evalHalf r v) z := by
  intro S out
  obtain ⟨dr,dz⟩ := evalHalf_hasDerivAt t x ht hx w r z
  exact ⟨firstJet_evalHalf t x ht hx w r z rt zx,
    (firstJet_selected t x ht hx w r z rt zx 1).trans dr.deriv.symm,
    (firstJet_selected t x ht hx w r z rt zx 2).trans dz.deriv.symm⟩
end
end AlpogeBuckmaster.Translation.JetSpline
