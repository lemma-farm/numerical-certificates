import Auxiliary.CellMoments

namespace AlpogeBuckmaster.Translation.CellPolynomials
open NumericalCertificates
noncomputable section

def coeffCoord (t : Fin n) (c : Fin 3) (p : Fin m) (q : Fin k) : Coord [n,3,m,k] :=
  Fin.cases t (Fin.cases c (Fin.cases p (Fin.cases q (fun a => Fin.elim0 a))))

private def four (n m k : ℕ) : (Fin n × Fin 3 × Fin m × Fin k) ≃ Coord [n,3,m,k] where
  toFun t := coeffCoord t.1 t.2.1 t.2.2.1 t.2.2.2
  invFun u := (u 0,u 1,u 2,u 3)
  left_inv _ := rfl
  right_inv u := by
    funext a
    exact Fin.cases rfl (fun b => Fin.cases rfl (fun c => Fin.cases rfl
      (fun d => Fin.cases rfl (fun e => Fin.elim0 e) d) c) b) a

theorem sumCoefficients (f : Coord [n,3,m,k] → ℂ) : ∑ u, f u =
    ∑ t, ∑ c, ∑ p, ∑ q, f (coeffCoord t c p q) := by
  rw [← (four n m k).sum_comp f]
  simp_rw [Fintype.sum_prod_type]
  rfl

private def gate (i j : ℕ) : ℂ := (((if (i : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ) : ℂ)

private theorem gate_fin (i j : Fin n) : gate i.val j.val = if i = j then 1 else 0 := by
  by_cases h : i=j <;> simp [gate,h,sub_eq_zero,show i.val = j.val ↔ i=j from Fin.ext_iff.symm]

private theorem collapse (a : Coord [n,m] → ℂ) (p : Fin n) (q : Fin m) :
    (∑ u, a u * gate p.val (u 0).val * gate q.val (u 1).val) = a (pairCoord p q) := by
  rw [sumMatrix]
  change (∑ i : Fin n, ∑ j : Fin m, a (pairCoord i j) * gate p.val i.val * gate q.val j.val) = _
  simp [gate_fin,mul_ite]

set_option maxHeartbeats 1800000 in
/-- The exact complex contraction run by the DSL, for every test count and
both independent degree bounds. -/
theorem gram_eval (tests dr dz : ℕ) (a : Tensor ⟨.complex,[tests,3,dr+1,dz+1]⟩)
    (l h b t : ℝ) (i j : Fin tests) :
    let r := (radialMoments dr .here (.next .here)).eval (endpoints l h)
    let z := (verticalMoments dz .here (.next .here)).eval (endpoints b t)
    ((testBlockMatrix tests dr dz).eval (.cons a (.cons (fun _ => l) (.cons (fun _ => h)
      (.cons (fun _ => b) (.cons (fun _ => t) .nil)))))).get .here (pairCoord i j) =
      ∑ c : Fin 3, ∑ p, ∑ s, ∑ q, ∑ v, a (coeffCoord j c p s) *
        starRingEnd ℂ (a (coeffCoord i c q v)) * ((r (pairCoord p q) * z (pairCoord s v) : ℝ) : ℂ) := by
  intro r z
  let weighted (u v : Coord [tests,3,dr+1,dz+1]) (x : Coord [dr+1,dr+1]) (y : Coord [dz+1,dz+1]) :=
    a u * starRingEnd ℂ (a v) * ((r x*z y : ℝ) : ℂ) * gate j.val (u 0).val *
      gate i.val (v 0).val * gate (u 1).val (v 1).val
  change (∑ u, ∑ v, ∑ x, ∑ y, weighted u v x y * gate (u 2).val (x 0).val *
    gate (v 2).val (x 1).val * gate (u 3).val (y 0).val * gate (v 3).val (y 1).val) = _
  have sumY (u v : Coord [tests,3,dr+1,dz+1]) (x : Coord [dr+1,dr+1]) :=
    collapse (fun y => weighted u v x y * gate (u 2).val (x 0).val * gate (v 2).val (x 1).val) (u 3) (v 3)
  have sumX (u v : Coord [tests,3,dr+1,dz+1]) :=
    collapse (fun x => weighted u v x (pairCoord (u 3) (v 3))) (u 2) (v 2)
  simp_rw [sumY,sumX,sumCoefficients]
  change (∑ t₁ : Fin tests, ∑ c₁ : Fin 3, ∑ p, ∑ s, ∑ t₂ : Fin tests, ∑ c₂ : Fin 3, ∑ q, ∑ v,
    a (coeffCoord t₁ c₁ p s) * starRingEnd ℂ (a (coeffCoord t₂ c₂ q v)) *
    ((r (pairCoord p q)*z (pairCoord s v) : ℝ) : ℂ) * gate j.val t₁.val *
      gate i.val t₂.val * gate c₁.val c₂.val) = _
  simp [gate_fin,mul_ite,Finset.sum_ite_irrel]

end
end AlpogeBuckmaster.Translation.CellPolynomials
