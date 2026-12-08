import Auxiliary.ScaledJetJacobi
import Translation.JetIndices

namespace AlpogeBuckmaster.Translation.ScaledJet
open NumericalCertificates RealNode JetSpline Breakdown.CertCell.GivenShape
noncomputable section

def indicator (i j : ℤ) : ℝ := ((if i-j=0 then 1 else 0 : ℤ) : ℝ)

theorem indicator_fin (i j : Fin n) : indicator i.val j.val = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [indicator,sub_eq_zero,h,Fin.ext_iff.symm]

private theorem node_indicator (a : Axis) (d : a.Dof) (i : Fin (a.cells+1)) (p : Fin a.depth) :
    indicator (a.address d).val ((i.val : ℤ)*a.depth+p.val) = if d=.inl (i,p) then 1 else 0 := by
  have h : ((a.address (.inl (i,p))).val : ℤ) = (i.val : ℤ)*a.depth+p.val := by
    rw [address_node, Nat.cast_add, Nat.cast_mul]
  rw [← h, indicator_fin]
  simp

private theorem bubble_indicator (a : Axis) (d : a.Dof) (i : Fin a.cells) (p : Fin a.bubbles) :
    indicator (a.address d).val ((a.nodes : ℤ)+(i.val : ℤ)*a.bubbles+p.val) =
      if d=.inr (i,p) then 1 else 0 := by
  have h : ((a.address (.inr (i,p))).val : ℤ) = (a.nodes : ℤ)+(i.val : ℤ)*a.bubbles+p.val := by
    rw [address_bubble, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
  rw [← h, indicator_fin]
  simp

private theorem sumRange_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (n : ℕ) (f : ℕ → Expr V .real) :
    (Expr.sumRange n f).eval env = ∑ p : Fin n, (f p.val).eval env := by
  rw [Expr.eval_sumRange]
  exact (Fin.sum_univ_eq_sum_range (fun p : ℕ => (f p).eval env) n).symm

private theorem width_eval (a : Axis) (k : Slot Γ (Vec (a.cells+1))) (env : Tuple Tensor Γ) (i : Fin a.cells) :
    (widths a k).eval env (vecCoord i) = env.get k (vecCoord i.succ) - env.get k (vecCoord i.castSucc) := by
  change (∑ u : Coord [a.cells+1], (indicator (u 0).val ((i.val : ℤ)+1) - indicator (u 0).val i.val) *
    env.get k u) = _
  have hs : ((i.succ.val : ℕ) : ℤ) = (i.val : ℤ)+1 := by simp [Fin.val_succ]
  rw [← hs]
  simp only [sub_mul, Finset.sum_sub_distrib]
  have pick (j : Fin (a.cells+1)) :
      (∑ u : Coord [a.cells+1], indicator (u 0).val j.val * env.get k u) =
        env.get k (vecCoord j) := sum_delta_vector_fin (env.get k) j
  rw [pick i.succ]
  have lo := pick i.castSucc
  simp only [Fin.val_castSucc] at lo
  rw [lo]

private theorem nodeEntries_eval (a : Axis) (scale : Slot Γ (Vec (a.cells+1))) (env : Tuple Tensor Γ)
    (d e : a.Dof) :
    (nodeEntries a scale).eval env (pairCoord (a.address d) (a.address e)) =
      match d,e with
      | .inl (i,p), .inl (j,q) => if i=j ∧ p=q then (env.get scale (vecCoord i))⁻¹ ^ p.val else 0
      | _, _ => 0 := by
  let r := a.address d
  let c := a.address e
  trans ∑ i : Fin (a.cells+1), indicator r.val c.val * ∑ p : Fin a.depth,
    indicator r.val ((i.val : ℤ)*a.depth+p.val) * (env.get scale (vecCoord i))⁻¹ ^ p.val
  · change (∑ u : Coord [a.cells+1], _) = _
    rw [sumVector]
    refine Finset.sum_congr rfl fun i _ => ?_
    change indicator r.val c.val * (Expr.sumRange _ _).eval _ = _
    rw [sumRange_eval]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    change indicator r.val ((i.val : ℤ)*a.depth+p.val) * ((((1 : ℤ) : ℝ) / env.get scale (vecCoord i))^p.val) = _
    simp only [Int.cast_one, one_div]
  · simp only [r, c, indicator_fin (a.address d), Equiv.apply_eq_iff_eq, node_indicator]
    rcases d with ⟨i,p⟩ | ⟨i,p⟩ <;> rcases e with ⟨j,q⟩ | ⟨j,q⟩ <;>
      simp [ite_and, ite_mul, mul_ite, Finset.sum_ite_irrel, eq_comm]

private theorem bubbleEntries_eval (a : Axis) (width : Slot Γ (Vec a.cells))
    (norm : Slot Γ (Vec a.bubbles)) (env : Tuple Tensor Γ) (d e : a.Dof) :
    (bubbleEntries a width norm).eval env (pairCoord (a.address d) (a.address e)) =
      match d,e with
      | .inr (i,s), .inr (k,j) => if i=k then
          let w := env.get width (vecCoord i)
          env.get norm (vecCoord j) * (4/w^2)^a.depth * (2/w)^s.val * (symmetricJacobi (2*a.depth) j).coeff s
        else 0
      | _, _ => 0 := by
  let r := a.address d
  let c := a.address e
  let address (i : Fin a.cells) (s : Fin a.bubbles) := (a.nodes : ℤ)+(i.val : ℤ)*a.bubbles+s.val
  let term (i : Fin a.cells) (h : Fin a.bubbles) : ℝ :=
    let w := env.get width (vecCoord i)
    env.get norm (vecCoord h) * (4/w^2)^a.depth * ∑ s : Fin a.bubbles,
      indicator r.val (address i s) * (2/w)^s.val * ∑ j : Fin a.bubbles,
        indicator c.val (address i j) * indicator h.val j.val * (symmetricJacobi (2*a.depth) j).coeff s
  trans ∑ i, ∑ h, term i h
  · change (∑ u : Coord [a.cells], ∑ v : Coord [a.bubbles], _) = _
    simp_rw [sumVector]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
    let w := env.get width (vecCoord i)
    change env.get norm (vecCoord h) * ((((4 : ℤ) : ℝ) / w^2)^a.depth) * (Expr.sumRange _ _).eval _ = _
    unfold term
    rw [sumRange_eval]
    norm_num only [Int.cast_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    change indicator r.val (address i s) * ((((2 : ℤ) : ℝ) / w)^s.val) * (Expr.sumRange _ _).eval _ = _
    rw [sumRange_eval]
    norm_num only [Int.cast_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change indicator c.val (address i j) * indicator h.val j.val * (jacobiCoeff _ _ _).eval _ = _
    rw [jacobiCoeff_eval]
  · simp only [term, address, r, c, bubble_indicator, indicator_fin]
    rcases d with ⟨i,p⟩ | ⟨i,s⟩ <;> rcases e with ⟨k,q⟩ | ⟨k,j⟩ <;>
      simp [ite_and, ite_mul, mul_ite, Finset.sum_ite_irrel]
    split <;> simp_all [mul_assoc]

def knotValues (a : Axis) (A : ScaledJetAxis) : Tensor (Vec (a.cells+1)) := fun i => A.breaks.getD (i 0).val 0
def scaleValues (a : Axis) (A : ScaledJetAxis) : Tensor (Vec (a.cells+1)) := fun i => A.scale.getD (i 0).val 1
def bubbleValues (a : Axis) (A : ScaledJetAxis) : Tensor (Vec a.bubbles) := fun i => A.bubbleConst.getD (i 0).val 0

def axisMatrix (a : Axis) (A : ScaledJetAxis) : Tensor (Mat a.width a.width) :=
  ((axis a).eval (.cons (knotValues a A) (.cons (scaleValues a A) (.cons (bubbleValues a A) .nil)))).get .here

private theorem vecCoord_zero (i : Fin n) : vecCoord i 0 = i := rfl

/-- With the declared nodal depth, the finite matrix has the paper's
entries for every valid degree of freedom. Divisions use Lean's field operations. -/
theorem axisMatrix_eval (a : Axis) (A : ScaledJetAxis) (depth : A.depth = a.depth) (d e : a.Dof) :
    (axisMatrix a A (pairCoord (a.address d) (a.address e)) : ℂ) =
      A.convert (a.paperDof d) (a.paperDof e) := by
  let n := (nodeEntries a (.here : Slot [Vec (a.cells+1)] _)).eval (.cons (scaleValues a A) .nil)
  let w := (widths a (.here : Slot [Vec (a.cells+1)] _)).eval (.cons (knotValues a A) .nil)
  let b := (bubbleEntries a (.here : Slot [Vec a.cells,Vec a.bubbles] _) (.next .here)).eval
    (.cons w (.cons (bubbleValues a A) .nil))
  let r := a.address d
  let c := a.address e
  have entry : axisMatrix a A (pairCoord r c) = n (pairCoord r c) + b (pairCoord r c) := by
    change (∑ u : Coord [a.width,a.width], ∑ v : Coord [a.width,a.width],
      (n u + b v) * indicator r.val (u 0).val * indicator c.val (u 1).val *
        indicator r.val (v 0).val * indicator c.val (v 1).val) = _
    simp_rw [sumMatrix]
    change (∑ i : Fin a.width, ∑ j : Fin a.width, ∑ k : Fin a.width, ∑ p : Fin a.width,
      (n (pairCoord i j) + b (pairCoord k p)) * indicator r.val i.val * indicator c.val j.val *
        indicator r.val k.val * indicator c.val p.val) = _
    simp [indicator_fin, mul_ite]
  rw [entry]
  dsimp only [r,c,n,b,w]
  rw [nodeEntries_eval, bubbleEntries_eval]
  rcases d with ⟨i,p⟩ | ⟨i,s⟩ <;> rcases e with ⟨k,q⟩ | ⟨k,j⟩ <;>
    simp [Axis.paperDof, ScaledJetAxis.convert, depth, scaleValues, bubbleValues, knotValues,
      width_eval, Tuple.get, vecCoord_zero, ← Fin.ext_iff, apply_ite (fun r : ℝ => (r : ℂ))]

end
end AlpogeBuckmaster.Translation.ScaledJet
