import Translation.JetPointBasis
import Translation.JetCoefficients
import Translation.JetMesh

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape Polynomial
open Breakdown.CellCert.GivenFields (cellIndex tDeriv xDeriv)
noncomputable section
/-- The profile reads the value, radial-chart partial, and height-chart partial in this order. -/
def firstOrders (m : Fin 3) : Fin 2 × Fin 2 := ![(0,0),(1,0),(0,1)] m

private def gateR (i j : ℕ) : ℝ := ((if (i : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ)

private theorem gateR_fin (i j : Fin n) : gateR i.val j.val = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [gateR, h, sub_eq_zero, Fin.ext_iff.symm]

private def orderWeight (m : Fin 3) (i j : Fin 2) :=
  gateR m.val 0 * gateR i.val 0 * gateR j.val 0 +
    gateR m.val 1 * gateR i.val 1 * gateR j.val 0 +
    gateR m.val 2 * gateR i.val 0 * gateR j.val 1

private theorem orderWeight_eq (m : Fin 3) (i j : Fin 2) :
    orderWeight m i j = if (i,j)=firstOrders m then 1 else 0 := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;> norm_num [orderWeight, gateR, firstOrders]

set_option maxHeartbeats 1600000 in
theorem firstJet_contraction (t x : Axis) (ht : 1 ≤ t.order) (hx : 1 ≤ x.order)
    (w : Tensor (Data t x)) (u v : ℝ) (m : Fin 3) :
    let c := (coefficients t x (.here : Slot [Data t x] _)).eval (.cons w .nil)
    let A := pointTable t 0 w u
    let B := pointTable x (t.cells+1) w v
    ((firstJet t x ht hx).eval (.cons w (.cons (fun _ => u) (.cons (fun _ => v) .nil)))).get
      .here (vecCoord m) = ∑ p : Fin t.width, ∑ q : Fin x.width, c (pairCoord p q) *
        ((A (pairCoord (firstOrders m).1 p)*B (pairCoord (firstOrders m).2 q) : ℝ) : ℂ) := by
  intro c A B
  let term (s : Coord [t.width,x.width]) (a : Coord [2,t.width]) (b : Coord [2,x.width]) :=
    c s * ((A a*B b*orderWeight m (a 0) (b 0) : ℝ) : ℂ) *
      (gateR (s 0).val (a 1).val : ℂ) * (gateR (s 1).val (b 1).val : ℂ)
  change (∑ s, ∑ a, ∑ b, term s a b) = _
  simp_rw [sumMatrix]
  change (∑ p : Fin t.width, ∑ q : Fin x.width, ∑ i : Fin 2, ∑ l : Fin t.width,
    ∑ j : Fin 2, ∑ d : Fin x.width, c (pairCoord p q) *
      ((A (pairCoord i l)*B (pairCoord j d)*orderWeight m i j : ℝ) : ℂ) *
        (gateR p.val l.val : ℂ) * (gateR q.val d.val : ℂ)) = _
  obtain ⟨r,s,e⟩ : ∃ r s, firstOrders m = (r,s) := ⟨_,_,rfl⟩
  simp [orderWeight_eq, e, gateR_fin, Prod.ext_iff, ite_and, apply_ite]

/-- Mixed polynomial traces of the authors' separated expansion, on any cell. -/
theorem piece_mixed_eval (H : Breakdown.CertCell.GivenShape.JetSpline) (i j dt dx : ℕ) (r z : ℝ) :
    MvPolynomial.eval ![(r : ℂ),(z : ℂ)] (xDeriv dx (tDeriv dt (H.toSpline.piece i j))) =
      ∑ p ∈ H.tAxis.dofs, ∑ q ∈ H.xAxis.dofs,
        H.coef p q * (derivative^[dt] (H.tAxis.dofPoly i p)).eval (r : ℂ) *
          (derivative^[dx] (H.xAxis.dofPoly j q)).eval (z : ℂ) := by
  simp only [Breakdown.CertCell.GivenShape.JetSpline.toSpline, tDeriv, xDeriv, iterate_pderiv_sum,
    embedFirst, embedSecond, mixed_pderiv_separated (show (0 : Fin 2) ≠ 1 by decide),
    map_sum, map_mul, MvPolynomial.eval_C, eval_axis_polynomial]
  rfl

/-- On either closed cell containing the query, the three actual outputs are
the value and the two first partial polynomial traces of the decoded spline. -/
theorem firstJet_on_cell (t x : Axis) (ht : 1 ≤ t.order) (hx : 1 ≤ x.order)
    (w : (mesh t x).witness) (r z : ℝ) (i : Fin t.cells) (j : Fin x.cells)
    (rt : (decode t x w.val).tAxis.breaks.getD i.val 0 ≤ r)
    (tr : r ≤ (decode t x w.val).tAxis.breaks.getD (i.val+1) 0)
    (zx : (decode t x w.val).xAxis.breaks.getD j.val 0 ≤ z)
    (xz : z ≤ (decode t x w.val).xAxis.breaks.getD (j.val+1) 0) (m : Fin 3) :
    let H := decode t x w.val
    let dt := (firstOrders m).1.val
    let dx := (firstOrders m).2.val
    ((firstJet t x ht hx).eval (.cons w.val (.cons (fun _ => r) (.cons (fun _ => z) .nil)))).get
      .here (vecCoord m) = MvPolynomial.eval ![(r : ℂ),(z : ℂ)]
        (xDeriv dx (tDeriv dt (H.toSpline.piece i.val j.val))) := by
  intro H dt dx
  obtain ⟨tmesh,xmesh⟩ := decoded_axes t x w
  have rows (f : JetDof → ℂ) : (∑ p ∈ H.tAxis.dofs, f p) = ∑ p : t.Dof, f (t.paperDof p) :=
    sum_paperDof t w.val 0 f
  have cols (f : JetDof → ℂ) : (∑ q ∈ H.xAxis.dofs, f q) = ∑ q : x.Dof, f (x.paperDof q) :=
    sum_paperDof x w.val (t.cells+1) f
  rw [firstJet_contraction, ← t.address.sum_comp]
  rw [piece_mixed_eval, rows]
  apply Finset.sum_congr rfl
  intro p _
  rw [← x.address.sum_comp, cols]
  apply Finset.sum_congr rfl
  intro q _
  rw [← decode_coef_eq_table w.val (t.paperDof p) (x.paperDof q) _ _ (index_paperDof t p) (index_paperDof x q)]
  rw [Complex.ofReal_mul, pointTable_on_cell t 0 w.val r ht _ p i tmesh.sorted rt tr,
    pointTable_on_cell x (t.cells+1) w.val z hx _ q j xmesh.sorted zx xz]
  exact (mul_assoc _ _ _).symm

/-- The public point evaluator selects the same three traces as the paper,
including its convention at interior knots and at the chart endpoints. -/
theorem firstJet_selected (t x : Axis) (ht : 1 ≤ t.order) (hx : 1 ≤ x.order)
    (w : (mesh t x).witness) (r z : ℝ) (rt : r ∈ Set.Icc 0 1) (zx : z ∈ Set.Icc (-1) 1)
    (m : Fin 3) :
    let H := decode t x w.val
    ((firstJet t x ht hx).eval (.cons w.val (.cons (fun _ => r) (.cons (fun _ => z) .nil)))).get
      .here (vecCoord m) = MvPolynomial.eval ![(r : ℂ),(z : ℂ)] (xDeriv (firstOrders m).2.val
        (tDeriv (firstOrders m).1.val (H.toSpline.piece
          (cellIndex H.tAxis.breaks r) (cellIndex H.xAxis.breaks z)))) := by
  intro H
  obtain ⟨tmesh,xmesh⟩ := decoded_axes t x w
  obtain ⟨i,ii,li,hi⟩ := selected_cell t w.val 0 0 1 r tmesh zero_lt_one rt
  obtain ⟨j,ij,lj,hj⟩ := selected_cell x w.val (t.cells+1) (-1) 1 z xmesh (by norm_num) zx
  exact (firstJet_on_cell t x ht hx w r z i j li hi lj hj m).trans (by rw [← ii, ← ij]; rfl)

theorem firstJet_evalHalf (t x : Axis) (ht : 1 ≤ t.order) (hx : 1 ≤ x.order)
    (w : (mesh t x).witness) (r z : ℝ) (rt : r ∈ Set.Icc 0 1) (zx : z ∈ Set.Icc (-1) 1) :
    ((firstJet t x ht hx).eval (.cons w.val (.cons (fun _ => r) (.cons (fun _ => z) .nil)))).get
      .here (vecCoord 0) = (decode t x w.val).toSpline.evalHalf r z :=
  firstJet_selected t x ht hx w r z rt zx 0

end
end AlpogeBuckmaster.Translation.JetSpline
