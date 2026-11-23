import Certificate.CellLeafMargins
import Translation.CellLeafData
import Auxiliary.ModeCover

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Breakdown.CertCell.CellCalculus
open ModeCover (scalarArgs)
noncomputable section

def floorArgs (f : Tensor (Vec 5)) (ε : ℝ) : Tuple Tensor [Vec 5,R0] :=
  .cons f (.cons (fun _ => ε) .nil)

private theorem floorSigns_eval (f : Tensor (Vec 5)) (ε : ℝ) :
    floorSigns.eval (floorArgs f ε) = scalarArgs [f (vecCoord 0), ε + f (vecCoord 1)] := by
  let read (j : Fin 5) := ∑ u : Coord [5], (((if (u 0).val-(j.val : ℤ)=0 then 1 else 0 : ℤ) : ℝ) * f u)
  have get (j : Fin 5) : read j = f (vecCoord j) := sum_delta_vector_fin f j
  change scalarArgs [read 0, ∑ _ : Coord [], ∑ _ : Coord [], (read 1 + ε)] = _
  simp only [scalarArgs]
  simp [Coord, get, add_comm]

theorem floorSigns_iff (f : Tensor (Vec 5)) :
    (∀ ε, 0 < ε → allPositive [[],[]] (floorSigns.eval (floorArgs f ε))) ↔
      0 < f (vecCoord 0) ∧ 0 ≤ f (vecCoord 1) := by
  simp only [floorSigns_eval]
  change (∀ ε, 0 < ε → (∀ _ : Coord [], 0 < f (vecCoord 0)) ∧
    (∀ _ : Coord [], 0 < ε + f (vecCoord 1)) ∧ True) ↔ _
  let o : Coord [] := fun i => Fin.elim0 i
  constructor
  · intro h
    exact ⟨(h 1 zero_lt_one).1 o, (nonnegative_iff_positive_slack _).2 fun ε he => by
      simpa only [add_comm] using (h ε he).2.1 o⟩
  · rintro ⟨hp,hn⟩ ε he
    exact ⟨fun _ => hp, fun _ => add_pos_of_pos_of_nonneg he hn, trivial⟩

def marginArgs (T : LeafValues) (i : CellMesh.Key) (coef : ModeCoefficients) (ch : ModeCharges)
    (p : ℝ × ℝ) (ε : ℝ) :=
  scalarArgs [T.hessFloor i, T.curlHessFloor i, coef.hess, coef.curlHess,
    ch.product i p, ch.gradient i p, ch.length i p, ε]

private theorem margins_eval (h c a b u v l ε : ℝ) :
    margins.eval (scalarArgs [h,c,a,b,u,v,l,ε]) =
      scalarArgs [ε+(a-h),ε+(b-c),ε+u,ε+v,l] := by
  change scalarArgs [∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+a-h),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+b-c),
    ∑ _ : Coord [], ∑ _ : Coord [], (ε+u), ∑ _ : Coord [], ∑ _ : Coord [], (ε+v), l] = _
  simp only [scalarArgs]
  simp [Coord, sub_eq_add_neg, add_assoc]

theorem margins_iff (T : LeafValues) (i : CellMesh.Key) (coef : ModeCoefficients) (ch : ModeCharges)
    (p : ℝ × ℝ) :
    (∀ ε, 0 < ε → allPositive [[],[],[],[],[]] (margins.eval (marginArgs T i coef ch p ε))) ↔
      T.hessFloor i ≤ coef.hess ∧ T.curlHessFloor i ≤ coef.curlHess ∧
        0 ≤ ch.product i p ∧ 0 ≤ ch.gradient i p ∧ 0 < ch.length i p := by
  simp only [marginArgs, margins_eval]
  refine (ModeCover.weak_strict_args [coef.hess-T.hessFloor i, coef.curlHess-T.curlHessFloor i,
    ch.product i p,ch.gradient i p] [ch.length i p]).trans ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, sub_nonneg, and_assoc]

end
end AlpogeBuckmaster.Translation.CellLeaf
