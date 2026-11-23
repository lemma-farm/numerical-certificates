import Auxiliary.JetTables
import Translation.JetCellBasis
import Translation.JetCoefficients
import Translation.JetMesh
import Translation.JetCellSelection

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape Polynomial
open Breakdown.CellCert.GivenFields (cellIndex tDeriv xDeriv)
noncomputable section

/-- The physical point queried in this cell by an unrestricted scalar test. -/
def cellPoint (A : JetAxis) (i : ℕ) (u : ℝ) : ℝ :=
  let l := A.breaks.getD i 0
  let h := A.breaks.getD (i+1) 0
  l + (h-l)*min 1 (max 0 u)

theorem cellTable_derivative (a : Axis) (k offset : ℕ) (w : Tensor (Vec n)) (u : ℝ)
    (i : Fin a.cells) (d : a.Dof) (sorted : (a.decode w offset).breaks.Pairwise (· < ·)) :
    let A := a.decode w offset
    ((cellTable a k offset w u (pairCoord i (a.address d)) : ℝ) : ℂ) =
      (derivative^[k] (A.dofPoly i.val (a.paperDof d))).eval (cellPoint A i.val u : ℂ) := by
  intro A
  apply cellTable_entry a k offset w u i (a.address d) (fun y => (y : ℂ) = _)
  intro V env cell col lo hi q hc hd hl hr hq
  have l := (axis_knot a w offset i.castSucc).trans hl.symm
  have h := (axis_knot a w offset i.succ).trans hr.symm
  have mono : StrictMono (fun j : Fin (a.cells+1) => vectorEntry w (offset+j.val)) :=
    List.pairwise_ofFn.mp sorted
  have gap : (hi.eval env : ℝ) ≠ lo.eval env := by
    rw [hl, hr]
    exact (mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne'
  rw [basis_derivative env a k i d A rfl rfl cell col lo hi q hc hd l h gap]
  simp only [cellPoint, hq]
  rw [← l, ← h]
  rfl

/-- All entries of one DSL output, including every one-sided boundary trace.
The certificate supplies the strictly increasing knots in both directions. -/
theorem evaluate_on_cell (t x : Axis) (dt dx : ℕ) (w : (mesh t x).witness)
    (i : Fin t.cells) (j : Fin x.cells) (u v : ℝ) :
    let H := decode t x w.val
    let r := cellPoint H.tAxis i.val u
    let z := cellPoint H.xAxis j.val v
    ((evaluate t x dt dx).eval (.cons w.val (.cons (fun _ => u) (.cons (fun _ => v) .nil)))).get
      .here (pairCoord i j) =
      ∑ p ∈ H.tAxis.dofs, ∑ q ∈ H.xAxis.dofs,
        H.coef p q * (derivative^[dt] (H.tAxis.dofPoly i.val p)).eval (r : ℂ) *
          (derivative^[dx] (H.xAxis.dofPoly j.val q)).eval (z : ℂ) := by
  intro H r z
  obtain ⟨ht,hx⟩ := decoded_axes t x w
  rw [evaluate_contraction, ← t.address.sum_comp]
  have rows (f : JetDof → ℂ) : (∑ p ∈ H.tAxis.dofs, f p) = ∑ p : t.Dof, f (t.paperDof p) :=
    sum_paperDof t w.val 0 f
  have cols (f : JetDof → ℂ) : (∑ q ∈ H.xAxis.dofs, f q) = ∑ q : x.Dof, f (x.paperDof q) :=
    sum_paperDof x w.val (t.cells+1) f
  rw [rows]
  apply Finset.sum_congr rfl
  intro p _
  rw [← x.address.sum_comp, cols]
  apply Finset.sum_congr rfl
  intro q _
  rw [← decode_coef_eq_table w.val (t.paperDof p) (x.paperDof q) _ _ (index_paperDof t p) (index_paperDof x q)]
  rw [Complex.ofReal_mul, cellTable_derivative t dt 0 w.val u i p ht.sorted,
    cellTable_derivative x dx (t.cells+1) w.val v j q hx.sorted]
  exact (mul_assoc _ _ _).symm

/-- Every mixed-order contraction is the corresponding iterated partial of
the authors' bivariate cell polynomial. -/
theorem evaluate_piece_derivative (t x : Axis) (dt dx : ℕ) (w : (mesh t x).witness)
    (i : Fin t.cells) (j : Fin x.cells) (u v : ℝ) :
    let H := decode t x w.val
    let r := cellPoint H.tAxis i.val u
    let z := cellPoint H.xAxis j.val v
    ((evaluate t x dt dx).eval (.cons w.val (.cons (fun _ => u) (.cons (fun _ => v) .nil)))).get
      .here (pairCoord i j) = MvPolynomial.eval ![(r : ℂ),(z : ℂ)]
        (xDeriv dx (tDeriv dt (H.toSpline.piece i.val j.val))) := by
  intro H r z
  rw [evaluate_on_cell]
  simp only [Breakdown.CertCell.GivenShape.JetSpline.toSpline, tDeriv, xDeriv, iterate_pderiv_sum,
    embedFirst, embedSecond, mixed_pderiv_separated (show (0 : Fin 2) ≠ 1 by decide),
    map_sum, map_mul, MvPolynomial.eval_C, eval_axis_polynomial]
  rfl

/-- At order zero the actual tensor-map output equals the paper's bivariate
polynomial on the same cell at the physical point selected by the two seeds. -/
theorem evaluate_piece (t x : Axis) (w : (mesh t x).witness)
    (i : Fin t.cells) (j : Fin x.cells) (u v : ℝ) :
    let H := decode t x w.val
    let r := cellPoint H.tAxis i.val u
    let z := cellPoint H.xAxis j.val v
    ((evaluate t x 0 0).eval (.cons w.val (.cons (fun _ => u) (.cons (fun _ => v) .nil)))).get
      .here (pairCoord i j) = MvPolynomial.eval ![(r : ℂ),(z : ℂ)] (H.toSpline.piece i.val j.val) :=
  (evaluate_on_cell t x 0 0 w i j u v).trans (decoded_piece_eval t x w.val i.val j.val _ _).symm

/-- The normalized seed for a physical point on the specified cell. -/
def cellSeed (A : JetAxis) (i : ℕ) (z : ℝ) : ℝ :=
  (z-A.breaks.getD i 0)/(A.breaks.getD (i+1) 0-A.breaks.getD i 0)

private theorem cellPoint_seed (A : JetAxis) (i : ℕ) (z : ℝ)
    (hl : A.breaks.getD i 0 ≤ z) (hu : z ≤ A.breaks.getD (i+1) 0) :
    cellPoint A i (cellSeed A i z) = z := by
  let l := A.breaks.getD i 0
  let h := A.breaks.getD (i+1) 0
  change l ≤ z at hl
  change z ≤ h at hu
  change l+(h-l)*min 1 (max 0 ((z-l)/(h-l))) = z
  rcases (hl.trans hu).eq_or_lt with he | he
  · have hz := le_antisymm hl (hu.trans he.ge)
    simp [← he, ← hz]
  · have gap := sub_pos.mpr he
    rw [max_eq_right (div_nonneg (sub_nonneg.mpr hl) gap.le),
      min_eq_right ((div_le_one gap).mpr (sub_le_sub_right hu _))]
    field_simp
    ring

/-- On the whole closed chart the paper's two cell indices are in bounds.
Using the explicit normalized seeds on those cells, one DSL output recovers
the paper's selected mixed polynomial trace at every order. -/
theorem evaluate_selected (t x : Axis) (w : (mesh t x).witness) (r z : ℝ)
    (hr : r ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc (-1) 1) :
    let H := decode t x w.val
    ∃ i : Fin t.cells, ∃ j : Fin x.cells,
      cellIndex H.tAxis.breaks r = i.val ∧ cellIndex H.xAxis.breaks z = j.val ∧
      ∀ dt dx : ℕ,
        ((evaluate t x dt dx).eval (.cons w.val (.cons (fun _ => cellSeed H.tAxis i.val r)
          (.cons (fun _ => cellSeed H.xAxis j.val z) .nil)))).get .here (pairCoord i j) =
          MvPolynomial.eval ![(r : ℂ),(z : ℂ)] (xDeriv dx (tDeriv dt (H.toSpline.piece i.val j.val))) := by
  intro H
  obtain ⟨ht,hx⟩ := decoded_axes t x w
  obtain ⟨i,ii,li,hi⟩ := selected_cell t w.val 0 0 1 r ht zero_lt_one hr
  obtain ⟨j,ij,lj,hj⟩ := selected_cell x w.val (t.cells+1) (-1) 1 z hx (by norm_num) hz
  refine ⟨i,j,ii,ij,fun dt dx => ?_⟩
  exact (evaluate_piece_derivative t x dt dx w i j _ _).trans (by
    rw [cellPoint_seed H.tAxis i.val r li hi, cellPoint_seed H.xAxis j.val z lj hj])

/-- At order zero this is exactly the paper's public spline evaluator. -/
theorem evaluate_evalHalf (t x : Axis) (w : (mesh t x).witness) (r z : ℝ)
    (hr : r ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc (-1) 1) :
    let H := decode t x w.val
    ∃ i : Fin t.cells, ∃ j : Fin x.cells,
      cellIndex H.tAxis.breaks r = i.val ∧ cellIndex H.xAxis.breaks z = j.val ∧
      ((evaluate t x 0 0).eval (.cons w.val (.cons (fun _ => cellSeed H.tAxis i.val r)
        (.cons (fun _ => cellSeed H.xAxis j.val z) .nil)))).get .here (pairCoord i j) =
          H.toSpline.evalHalf r z := by
  intro H
  obtain ⟨i,j,ii,ij,h⟩ := evaluate_selected t x w r z hr hz
  refine ⟨i,j,ii,ij,(h 0 0).trans ?_⟩
  change _ = MvPolynomial.eval _ (H.toSpline.piece (cellIndex H.tAxis.breaks r) (cellIndex H.xAxis.breaks z))
  rw [ii,ij]
  rfl

end
end AlpogeBuckmaster.Translation.JetSpline
