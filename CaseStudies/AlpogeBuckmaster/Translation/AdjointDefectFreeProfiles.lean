import Certificate.AdjointDefectFreeProfiles
import Translation.AdjointDefectFreeSecants
import Translation.AdjointDefectDualLimit

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect Filter MeasureTheory
open ShiftEnclosure (vectorTensor)
open scoped Topology

open private secantMap secantMap_basis from Translation.AdjointDefectFreeSecants
open private gate from Translation.AdjointDefectSecantSamples

noncomputable section

set_option maxHeartbeats 800000

private theorem parameterMoveAxis_eval (i : Fin 3) (w : Tensor P) (q : Fin k → ℝ)
    (σ : ℝ) (y : Space) (h : ℝ) :
    (parameterMoveAxis i P k).eval (radialSecantArgs w q σ y h) =
      sampleArgs w q σ (y+h • unitVector i) := by
  simp only [parameterMoveAxis, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  let reorder : TensorMap [P,R0,Vec 3,Vec k] [P,Vec k,R0,Vec 3] :=
    tensorMap [v,t,x,c] => yieldTensors [v,c,t,x]
  change reorder.eval (((moveAxis i P).eval (secantQuery w σ y h)).append
    (.cons (a := Vec k) (fun u => q (u 0)) .nil)) = _
  rw [moveAxis_eval]
  rfl

attribute [local irreducible] parameterMoveAxis

private theorem parameterFieldSecants_eval (f : TensorMap [P,Vec k,R0,Vec 3] [Vec 3])
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (F : Space → Space) (y : Space) (h : ℝ)
    (f_eval : ∀ x, f.eval (sampleArgs w q σ x) = .cons (vectorTensor (F x)) .nil) :
    (parameterFieldSecants f).eval (radialSecantArgs w q σ y h) =
      .cons (matrixTensor (secantMap F y h)) .nil := by
  let inputs := (((.cons (vectorTensor (F y)) .nil : Tuple Tensor [Vec 3]).append
    (.cons (vectorTensor (F (y+h • unitVector 0))) .nil)).append
    ((.cons (vectorTensor (F (y+h • unitVector 1))) .nil : Tuple Tensor [Vec 3]).append
      (.cons (vectorTensor (F (y+h • unitVector 2))) .nil))).append (.cons (a := R0) (fun _ => h) .nil)
  have mapEval : (parameterFieldSecants f).eval (radialSecantArgs w q σ y h) = secantColumns.eval inputs := by
    simp only [parameterFieldSecants, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, parameterMoveAxis_eval]
    change secantColumns.eval ((((f.eval (sampleArgs w q σ y)).append
      (f.eval (sampleArgs w q σ (y+h • unitVector 0)))).append
      ((f.eval (sampleArgs w q σ (y+h • unitVector 1))).append
      (f.eval (sampleArgs w q σ (y+h • unitVector 2))))).append
      (.cons (a := R0) (fun _ => h) .nil)) = _
    simp only [f_eval, inputs]
  have coord (i j : Fin 3) :
      (secantColumns.eval inputs).get .here (pairCoord i j) = matrixTensor (secantMap F y h) (pairCoord i j) := by
    have basis := congrArg (fun v : Space => v i) (secantMap_basis F y h j)
    rw [show (matrixTensor (secantMap F y h)) (pairCoord i j) = _ from basis]
    simp only [inputs, Tuple.append]
    rw [secantColumns_eval]
    fin_cases j <;>
      norm_num [gate, secant, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [mapEval]
  have tuple (t : Tuple Tensor [Mat 3 3]) :
      t = .cons (t.get .here) .nil := by cases t with | cons _ tail => cases tail; rfl
  rw [tuple (secantColumns.eval inputs)]
  apply congrArg (fun v : Tensor (Mat 3 3) => Tuple.cons v .nil)
  funext u
  have eta : u = pairCoord (u 0) (u 1) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun b => Fin.elim0 b) j) i
  rw [eta]
  exact coord (u 0) (u 1)

attribute [local irreducible] parameterFieldSecants

private theorem freeProfileSecants_eval (f z : TensorMap [P,Vec k,R0,Vec 3] [Vec 3])
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (F Z : Space → Space) (y : Space) (h : ℝ)
    (f_eval : ∀ x, f.eval (sampleArgs w q σ x) = .cons (vectorTensor (F x)) .nil)
    (z_eval : z.eval (sampleArgs w q σ y) = .cons (vectorTensor (Z y)) .nil) :
    radialSecantSample (freeProfileSecants f z) w q σ y h =
      transposeApply (secantMap F y h) (Z y) := by
  have sample : (freeProfileSecants f z).eval (radialSecantArgs w q σ y h) =
      transposeVector.eval (.cons (matrixTensor (secantMap F y h)) (.cons (vectorTensor (Z y)) .nil)) := by
    simp only [freeProfileSecants, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    change transposeVector.eval (((parameterFieldSecants f).eval (radialSecantArgs w q σ y h)).append
      (z.eval (sampleArgs w q σ y))) = _
    simp only [parameterFieldSecants_eval f w q σ F y h f_eval, z_eval, Tuple.append]
  unfold radialSecantSample
  rw [sample]
  ext i
  exact transposeVector_eval (secantMap F y h) (Z y) i

/-- The linked free tangent and adjoint value checks converge to the actual
free transpose term. A common spatial full-measure set handles each time. -/
theorem freeProfile_ae_tendsto (f z : TensorMap [P,Vec k,R0,Vec 3] [Vec 3])
    (w : Tensor P) (q : Fin k → ℝ) (F Z : ℝ → Space → Space)
    (f_eval : ∀ σ x, f.eval (sampleArgs w q σ x) = .cons (vectorTensor (F σ x)) .nil)
    (z_eval : ∀ σ y, z.eval (sampleArgs w q σ y) = .cons (vectorTensor (Z σ y)) .nil)
    (diff : ∀ᵐ y : Space ∂volume, ∀ σ, DifferentiableAt ℝ (F σ) y) :
    ∀ᵐ y : Space ∂volume, ∀ σ, Tendsto (radialSecantSample (freeProfileSecants f z) w q σ y)
      (𝓝[>] (0 : ℝ)) (𝓝 (transposeApply (fderiv ℝ (F σ) y) (Z σ y))) := by
  filter_upwards [diff] with y hy σ
  have eq (h : ℝ) := freeProfileSecants_eval f z w q σ (F σ) (Z σ) y h (f_eval σ) (z_eval σ y)
  rw [show radialSecantSample (freeProfileSecants f z) w q σ y =
      (fun h => transposeApply (secantMap (F σ) y h) (Z σ y)) from funext eq]
  apply tendsto_finsetSum Finset.univ
  intro j _
  have step : Tendsto (fun h => secantMap (F σ) y h (unitVector j)) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ (F σ) y (unitVector j))) := by
    simp only [secantMap_basis]
    exact ((hy σ).hasFDerivAt.hasLineDerivAt (unitVector j)).tendsto_slope_zero_right
  have lin : Continuous (fun A : Space => inner ℝ A (Z σ y) • unitVector j) := by fun_prop
  exact lin.continuousAt.tendsto.comp step


/-- The finite weighted secant comparisons and radial envelope certify the
free transpose field at the same coefficient choice as the value maps. -/
theorem free_dual_of_radial_checks (layout : EnergyLayout P m k)
    (w : (energyCertificate layout).witness) (q : Fin k → ℝ)
    (f z : TensorMap [P,Vec k,R0,Vec 3] [Vec 3]) (F Z : ℝ → Space → Space)
    (f_eval : ∀ σ x, f.eval (sampleArgs w.val q σ x) = .cons (vectorTensor (F σ x)) .nil)
    (z_eval : ∀ σ y, z.eval (sampleArgs w.val q σ y) = .cons (vectorTensor (Z σ y)) .nil)
    (diff : ∀ᵐ y : Space ∂volume, ∀ σ, DifferentiableAt ℝ (F σ) y)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < m+1, vectorEntry (read layout.knots w.val) i <
      vectorEntry (read layout.knots w.val) (i+1))
    (pass : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      0 < ((radialSecantMargin layout (freeProfileSecants f z)).eval
        (radialSecantTestArgs w.val q σ y h ε)).get .here (fun i => Fin.elim0 i)) :
    DualBounded (fun σ y => transposeApply (fderiv ℝ (F σ) y) (Z σ y)) (2 * cap layout w.val) :=
  dual_of_radial_secant_checks layout w q (freeProfileSecants f z) _ origin ordered
    (freeProfile_ae_tendsto f z w.val q F Z f_eval z_eval diff) pass

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
