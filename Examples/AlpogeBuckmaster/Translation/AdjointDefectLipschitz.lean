import Certificate.AdjointDefectLipschitz
import Auxiliary.ShiftFields
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode Breakdown
open ShiftEnclosure (vectorTensor normSq normSq_eval)
open private diff_eval from Auxiliary.ShiftFields
noncomputable section

set_option maxHeartbeats 400000

def lipschitzArgs (F : Space → Space) (L ε : ℝ) (x y : Space) :
    Tuple Tensor [Vec 3,Vec 3,R0,R0] :=
  .cons (vectorTensor (x-y)) (.cons (vectorTensor (F x-F y))
    (.cons (fun _ => L) (.cons (fun _ => ε) .nil)))

theorem lipschitzMargin_eval (F : Space → Space) (L ε : ℝ) (x y : Space) (o : Coord []) :
    (lipschitzMargin.eval (lipschitzArgs F L ε x y)).get .here o =
      (L*‖x-y‖)^2 - ‖F x-F y‖^2 + ε := by
  let Γ := [Vec 3,Vec 3,R0,R0]
  let env := lipschitzArgs F L ε x y
  let dist := (normSq (.here : Slot Γ _)).eval env
  let delta := (normSq (.next (.next .here) : Slot (R0::Γ) _)).eval (.cons dist env)
  change (∑ _ : Coord [], ∑ u : Coord [], ∑ v : Coord [], ∑ _ : Coord [], (L^2*dist u-delta v+ε)) = _
  have hd (u : Coord []) : dist u = ‖x-y‖^2 :=
    normSq_eval (.here : Slot Γ _) env (x-y) (fun _ => rfl) u
  have hv (u : Coord []) : delta u = ‖F x-F y‖^2 :=
    normSq_eval (.next (.next .here) : Slot (R0::Γ) _) (.cons dist env) (F x-F y) (fun _ => rfl) u
  simp [Coord,hd,hv,mul_pow]

/-- The pointwise values checked by the tensor residual suffice for the
Lipschitz premise of the secant roundoff proof. -/
theorem lipschitzWith_of_value_checks (F : Space → Space) (L : NNReal)
    (pass : ∀ x y ε, 0 < ε →
      0 < (lipschitzMargin.eval (lipschitzArgs F L ε x y)).get .here (fun i => Fin.elim0 i)) :
    LipschitzWith L F := by
  apply lipschitzWith_iff_norm_sub_le.2
  intro x y
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.coe_nonneg (norm_nonneg _))).1
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε he
  simpa only [lipschitzMargin_eval] using pass x y ε he

def fieldPoint (v : Tensor P) (σ : ℝ) (x : Space) : Tuple Tensor [P,R0,Vec 3] :=
  .cons v (.cons (fun _ => σ) (.cons (vectorTensor x) .nil))

def pairArgs (v : Tensor P) (σ : ℝ) (x y : Space) (L ε : ℝ) : Tuple Tensor (PairQuery P) :=
  .cons v (.cons (fun _ => σ) (.cons (vectorTensor x) (.cons (vectorTensor y)
    (.cons (fun _ => L) (.cons (fun _ => ε) .nil)))))

private theorem subtractEval (x y : Space) :
    subtractSample.eval (.cons (vectorTensor x) (.cons (vectorTensor y) .nil)) =
      .cons (vectorTensor (x-y)) .nil := by
  let d := (ShiftEnclosure.differenceStep (.here : Slot [Vec 3,Vec 3] _) (.next .here)).eval
    (.cons (vectorTensor x) (.cons (vectorTensor y) .nil))
  change Tuple.cons (F := Tensor) d .nil = _
  congr 1
  funext u
  have hu : u = vecCoord (u 0) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [hu]
  exact diff_eval .here (.next .here) (.cons (vectorTensor x) (.cons (vectorTensor y) .nil)) (u 0)

set_option maxHeartbeats 800000 in
theorem pointLipschitz_eval (field : TensorMap [P,R0,Vec 3] [Vec 3]) (v : Tensor P) (σ L ε : ℝ)
    (F : Space → Space) (x y : Space)
    (left : field.eval (fieldPoint v σ x) = .cons (vectorTensor (F x)) .nil)
    (right : field.eval (fieldPoint v σ y) = .cons (vectorTensor (F y)) .nil) :
    (pointLipschitz field).eval (pairArgs v σ x y L ε) = lipschitzMargin.eval (lipschitzArgs F L ε x y) := by
  simp only [pointLipschitz, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change lipschitzMargin.eval (((subtractSample.eval (.cons (vectorTensor x) (.cons (vectorTensor y) .nil))).append
    (subtractSample.eval ((field.eval (fieldPoint v σ x)).append (field.eval (fieldPoint v σ y))))).append
      (.cons (a := R0) (fun _ => L) (.cons (a := R0) (fun _ => ε) .nil))) = _
  simp only [left, right, Tuple.append, subtractEval, lipschitzArgs]

/-- When a finite field evaluator represents the actual field, the two-point
tests on the packed candidate yield its spatial Lipschitz bound. -/
theorem lipschitzWith_of_packed_checks (field : TensorMap [P,R0,Vec 3] [Vec 3]) (v : Tensor P) (σ : ℝ)
    (F : Space → Space) (L : NNReal)
    (eval : ∀ x, field.eval (fieldPoint v σ x) = .cons (vectorTensor (F x)) .nil)
    (pass : ∀ x y ε, 0 < ε → 0 < ((pointLipschitz field).eval (pairArgs v σ x y L ε)).get
      .here (fun i => Fin.elim0 i)) : LipschitzWith L F := by
  refine lipschitzWith_of_value_checks F L fun x y ε he => ?_
  have h := pass x y ε he
  rw [pointLipschitz_eval field v σ L ε F x y (eval x) (eval y)] at h
  exact h

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
