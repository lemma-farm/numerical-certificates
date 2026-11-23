import Certificate.PressureTensor
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.PressureShape

open NumericalCertificates RealNode
open private withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real

noncomputable section

def valueResult (p t : ℝ) (g : Tensor (Vec 3)) : Tuple Tensor Result :=
  .cons (fun _ => p) (.cons (fun _ => t) (.cons g .nil))

theorem zeroResult_eval (env : Tuple Tensor Γ) :
    (zeroResult Γ).eval env = valueResult 0 0 (fun _ => 0) := rfl

private theorem sumScalar (x : ℝ) : (∑ _ : Coord [], x) = x := by simp [Coord]

private def weight (j : Fin 3) (u : Coord [3]) : ℝ :=
  ((if (j.val : ℤ) - (u 0).val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem pick (j : Fin 3) (f : Coord [3] → ℝ) :
    (∑ u, f u * weight j u) = f (vecCoord j) := by
  rw [sumVector]
  simp [weight, sub_eq_zero, vecCoord, ← Fin.ext_iff, mul_ite]

private theorem vecCoord_coord (u : Coord [3]) : vecCoord (u 0) = u := by
  funext a
  exact Fin.cases rfl (fun b => Fin.elim0 b) a

theorem addResults_eval (p t p' t' : ℝ) (g g' : Tensor (Vec 3)) :
    addResults.eval ((valueResult p t g).append (valueResult p' t' g')) =
      valueResult (p+p') (t+t') (fun j => g j+g' j) := by
  let grad (j : Coord [3]) : ℝ := ∑ u : Coord [3], ∑ v : Coord [3],
    (g u+g' v)*weight (j 0) u*weight (j 0) v
  change (Tuple.cons (a := R0) _ (.cons (a := R0) _ (.cons (a := Vec 3) _ .nil)) :
    Tuple Tensor Result) = _
  have hgrad : grad = fun j => g j+g' j := by
    funext j
    unfold grad
    simp only [pick, vecCoord_coord]
  unfold valueResult
  congr 3
  all_goals
    funext o
    simp only [Tuple.get, Step.eval, selectTensors, Tuple.append, scalarSlot,
      withVars, sumPositions, lookup, Expr.eval, sumScalar]

theorem scaleResult_eval (a p t : ℝ) (g : Tensor (Vec 3)) :
    scaleResult.eval (.cons (fun _ => a) (valueResult p t g)) =
      valueResult (a*p) (a*t) (fun j => a*g j) := by
  let grad (j : Coord [3]) : ℝ := ∑ _ : Coord [], ∑ u : Coord [3], a*g u*weight (j 0) u
  change valueResult (∑ _ : Coord [], ∑ _ : Coord [], a*p)
    (∑ _ : Coord [], ∑ _ : Coord [], a*t) grad = _
  have hgrad : grad = fun j => a*g j := by
    funext j
    simp only [grad, pick, vecCoord_coord, sumScalar]
  simp only [sumScalar, hgrad, valueResult]

theorem sumResults_eval (xs : List α) (map : α → TensorMap Γ Result) (env : Tuple Tensor Γ)
    (p t : α → ℝ) (g : α → Tensor (Vec 3))
    (h : ∀ a ∈ xs, (map a).eval env = valueResult (p a) (t a) (g a)) :
    (sumResults (xs.map map)).eval env =
      valueResult (xs.map p).sum (xs.map t).sum (fun j => (xs.map fun a => g a j).sum) := by
  induction xs with
  | nil => exact zeroResult_eval env
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self)
    have hxs := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (pipeMaps (pairMaps (map a) (sumResults (xs.map map))) addResults).eval env = _
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, ha, hxs, addResults_eval]
    rfl

theorem coefficientAt_eval (s : ProfileKey.Layout) (i : Fin s.parameters)
    (env : Tuple Tensor (AtPoint s n)) :
    (coefficientAt s i).eval env =
      .cons (fun _ => (env.get (.next (.next (.next (.next (.next (.next (.next .here))))))) :
        Tensor (Vec s.parameters)) (vecCoord i)) .nil := by
  let q : Tensor (Vec s.parameters) :=
    env.get (.next (.next (.next (.next (.next (.next (.next .here)))))))
  change (Tuple.cons (a := R0)
    (fun _ => ∑ u : Coord [s.parameters],
      ((if (↑(u 0).val : ℤ) - i.val = 0 then 1 else 0 : ℤ) : ℝ)*q u) .nil :
      Tuple Tensor [R0]) = _
  rw [sum_delta_vector_fin]

end
end AlpogeBuckmaster.Translation.PressureShape
