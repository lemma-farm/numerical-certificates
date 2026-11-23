import Certificate.WeightEnclosureSpeed
import Auxiliary.ShiftMesh
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode Breakdown
open TensorMap (pipeMaps pipeMaps_eval pairMaps_eval)
noncomputable section

def drift (W y : Space) (a : ℝ) : Space :=
  W + (1 / 2 : ℝ) • y - a • (-(y 1) • unitVector 0 + y 0 • unitVector 1)

private theorem drift_norm (W y : Space) (a : ℝ) :
    ‖drift W y a‖ =
      Real.sqrt ((W 0+y 0/2+a*y 1)^2+(W 1+y 1/2-a*y 0)^2+(W 2+y 2/2)^2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [drift, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, unitVector,
    PiLp.single_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  norm_num
  congr 1
  ring

def vector (y : Space) : Tensor (Vec 3) := fun u => y (u 0)

def driftArgs (W y : Space) (a : ℝ) : Tuple Tensor [Vec 3,Vec 3,R0] :=
  .cons (vector W) (.cons (vector y) (.cons (fun _ => a) .nil))

private theorem readVector (env : Tuple Tensor Γ) (p : Slot Γ (Vec 3)) (W : Space)
    (eq : env.get p = vector W) (j : Fin 3) (o : Coord []) :
    (ShiftEnclosure.readAt p j.val).eval env o = W j := by
  have h := ShiftEnclosure.readAt_eval p j.val env o
  change _ = ShiftEnclosure.packedEntry (env.get p) 0 j.val at h
  rw [h,eq,ShiftEnclosure.packedEntry,Nat.zero_add,dite_eq_left j.isLt]
  rfl

private theorem driftSq_eval (W y : Space) (a : ℝ) :
    driftSq.eval (driftArgs W y a) =
      .cons (fun _ => (W 0+y 0/2+a*y 1)^2+(W 1+y 1/2-a*y 0)^2+(W 2+y 2/2)^2) .nil := by
  let env := driftArgs W y a
  let vel (j : Fin 3) := (ShiftEnclosure.readAt (.here : Slot [Vec 3,Vec 3,R0] _) j.val).eval env
  let pos (j : Fin 3) := (ShiftEnclosure.readAt (.next .here : Slot [Vec 3,Vec 3,R0] _) j.val).eval env
  have hu (j : Fin 3) (u : Coord []) : vel j u = W j := readVector env _ W rfl j u
  have hx (j : Fin 3) (u : Coord []) : pos j u = y j := readVector env _ y rfl j u
  change Tuple.cons (F := Tensor) (a := R0) (fun _ =>
    ∑ u : Coord [], ∑ v : Coord [], ∑ w : Coord [], ∑ x : Coord [], ∑ z : Coord [], ∑ h : Coord [],
    ∑ _ : Coord [], ((vel 0 u+pos 0 x/2+a*pos 1 z)^2+(vel 1 v+pos 1 z/2-a*pos 0 x)^2+
      (vel 2 w+pos 2 h/2)^2)) .nil = _
  simp [hu,hx,Coord]

private theorem speedMargin_eval (sq b ε : ℝ) :
    speedMargin.eval (.cons (fun _ => sq) (.cons (fun _ => b) (.cons (fun _ => ε) .nil))) =
      .cons (fun _ => b-Real.sqrt sq+ε) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ =>
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (b-Real.sqrt sq+ε)) .nil = _
  simp [Coord]

def speedArgs (W y : Space) (a b ε : ℝ) : Tuple Tensor [Vec 3,Vec 3,R0,R0,R0] :=
  (driftArgs W y a).append (.cons (fun _ => b) (.cons (fun _ => ε) .nil))

theorem speedRows_eval (W y : Space) (a b ε : ℝ) :
    speedRows.eval (speedArgs W y a b ε) = .cons (fun _ => b-‖drift W y a‖+ε) .nil := by
  unfold speedRows
  simp only [pipeMaps_eval,pairMaps_eval]
  change speedMargin.eval ((driftSq.eval (driftArgs W y a)).append
    (.cons (fun _ => b) (.cons (fun _ => ε) .nil) : Tuple Tensor [R0,R0])) = _
  rw [driftSq_eval]
  simp only [Tuple.append,speedMargin_eval,drift_norm]

theorem speedCheck_mem (args : TensorMap (P :: T) [Vec 3,Vec 3,R0,R0,R0])
    (w : Tensor P) (xs : Tuple Tensor T) (W y : Space) (a b ε : ℝ)
    (eval : args.eval (.cons w xs) = speedArgs W y a b ε) :
    (speedCheck args).Mem w xs ↔ 0 < b-‖drift W y a‖+ε := by
  unfold Region.Mem speedCheck
  simp only [pipeMaps_eval,eval,speedRows_eval]
  exact ⟨fun h => h.1 (fun j => Fin.elim0 j),fun h => ⟨fun _ => h,trivial⟩⟩

/-- A bound verified at every absolute point also controls all rotated
queries when the speed envelope has the paper's axial invariance. -/
theorem speed_with_rotation (W : ℝ → Space → Space) (speed : Space → ℝ) (a : ℝ)
    (axis : IsAxisymmetric speed)
    (bound : ∀ σ x, ‖drift (W σ x) x a‖ ≤ speed x) :
    ∀ σ φ x, ‖drift (W σ (axialRot φ x)) (axialRot φ x) a‖ ≤ speed x := by
  intro σ φ x
  rw [← axis φ x]
  exact bound σ (axialRot φ x)

end
end AlpogeBuckmaster.Translation.WeightEnclosure
