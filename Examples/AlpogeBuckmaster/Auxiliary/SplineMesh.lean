import Translation.PlaneJoins

namespace AlpogeBuckmaster.Translation.Splines
open NumericalCertificates RealNode PlaneJoins
open Breakdown.CellCert.GivenFields (IsTensorMesh cellCount)
noncomputable section

def MeshPass (v : Tensor (Vec (n+1))) : Prop :=
  ∀ ε : ℝ, 0 < ε → allPositive [[n], [], []]
    ((meshAxis n).eval (.cons v (.cons (fun _ => ε) .nil)))

private theorem pick (f : Coord [n] → ℝ) (i : Fin n) :
    (∑ u, gate (k := .real) (u 0).val i.val * f u) = f (vecCoord i) := by
  rw [sumVector]
  change (∑ j : Fin n, gate (k := .real) j.val i.val * f (vecCoord j)) = _
  simp [gate_real_fin, ite_mul]

theorem meshAxis_geometry (v : Tensor (Vec (n+1))) (pass : MeshPass v) :
    let knots := v ∘ vecCoord
    StrictMono knots ∧ knots 0 = 0 ∧ knots (Fin.last n) = 1 := by
  intro knots
  let z : Coord [] := fun i => Fin.elim0 i
  have ends (ε : ℝ) (he : 0 < ε) : 0 < ε - |knots 0| ∧ 0 < ε - |knots (Fin.last n) - 1| := by
    have first := (pass ε he).2.1 z
    have last := (pass ε he).2.2.1 z
    change 0 < ∑ u : Coord [n+1], ∑ _ : Coord [],
      gate (k := .real) (u 0).val 0 * (ε - Real.sqrt ((v u)^2)) at first
    change 0 < ∑ u : Coord [n+1], ∑ _ : Coord [],
      gate (k := .real) (u 0).val n * (ε - Real.sqrt ((v u-1)^2)) at last
    simp only [Real.sqrt_sq_eq_abs] at first last
    have pickSlack (i : Fin (n+1)) (f : Coord [n+1] → ℝ) :
        (∑ u : Coord [n+1], ∑ _ : Coord [], gate (k := .real) (u 0).val i.val * f u) =
        f (vecCoord i) := by simpa [Coord] using pick f i
    exact ⟨first.trans_eq (pickSlack 0 (fun u => ε - |v u|)),
      last.trans_eq (pickSlack (Fin.last n) (fun u => ε - |v u - 1|))⟩
  have zero (r : ℝ) (h : ∀ ε : ℝ, 0 < ε → 0 < ε - |r|) : r = 0 := by
    by_contra hn
    have h₁ := h _ (abs_pos.mpr hn)
    simp at h₁
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_, zero _ (fun ε he => (ends ε he).1),
    sub_eq_zero.mp (zero _ (fun ε he => (ends ε he).2))⟩
  intro i
  have gap := (pass 1 zero_lt_one).1 (vecCoord i)
  have hcast : (i.val : ℤ) + 1 = ((i.val+1 : ℕ) : ℤ) := by norm_num
  change 0 < ∑ u : Coord [n+1],
    (((if ((u 0).val : ℤ) - (i.val + 1 : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) -
      gate (k := .real) (u 0).val i.val) * v u at gap
  rw [hcast] at gap
  change 0 < ∑ u : Coord [n+1],
    (gate (k := .real) (u 0).val i.succ.val - gate (k := .real) (u 0).val i.castSucc.val) * v u at gap
  simp only [sub_mul, Finset.sum_sub_distrib] at gap
  rw [pick v i.succ, pick v i.castSucc] at gap
  exact sub_pos.mp gap

theorem meshAxis_list (v : Tensor (Vec (n+1))) (pass : MeshPass v) :
    let l := List.ofFn (v ∘ vecCoord)
    l.Pairwise (· < ·) ∧ l.head? = some 0 ∧ l.getLast? = some 1 := by
  intro l
  obtain ⟨mono, first, last⟩ := meshAxis_geometry v pass
  refine ⟨List.pairwise_ofFn.mpr mono, ?_, ?_⟩
  · change (List.ofFn (v ∘ vecCoord)).head? = some 0
    rw [List.ofFn_succ]
    exact congrArg some first
  · change (List.ofFn (v ∘ vecCoord)).getLast? = some 1
    rw [List.ofFn_succ_last]
    simpa only [List.getLast?_append, List.getLast?_singleton, Option.some_or] using congrArg some last

/-- Both axes of the decoded spline use the knot threads checked by the DSL. -/
theorem mesh_valid (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (ht : MeshPass t) (hx : MeshPass x) :
    IsTensorMesh (decodeHalf t x c).mesh := by
  obtain ⟨ts,tf,tl⟩ := meshAxis_list t ht
  obtain ⟨xs,xf,xl⟩ := meshAxis_list x hx
  exact ⟨ts,xs,tf,tl,xf,xl⟩

theorem cellCount_ofFn (v : Tensor (Vec (n+1))) : cellCount (List.ofFn (v ∘ vecCoord)) = n := by
  simp [cellCount]

theorem knot_getD (v : Tensor (Vec (n+1))) (i : Fin (n+1)) (r : ℝ) :
    (List.ofFn (v ∘ vecCoord)).getD i.val r = v (vecCoord i) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]
  rfl

end
end AlpogeBuckmaster.Translation.Splines
