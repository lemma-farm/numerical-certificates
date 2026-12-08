import Translation.AdjointDefectSecantSamples

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect Filter
open ShiftEnclosure (vectorTensor)
open scoped Topology
set_option maxHeartbeats 1200000
noncomputable section

private def secantMap (F : Space → Space) (y : Space) (h : ℝ) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (Matrix.of fun a b => secant F y h b a))

private theorem secantMap_basis (F : Space → Space) (y : Space) (h : ℝ) (b : Fin 3) :
    secantMap F y h (unitVector b) = secant F y h b := by
  ext a
  change (Matrix.toEuclideanLin (Matrix.of fun i j => secant F y h j i) (unitVector b)) a = _
  simp [Matrix.toLpLin_apply, unitVector, EuclideanSpace.single]

/-- Bound the paper's free transpose term from the actual tangent values.
The zero derivative fallback needs only the sign of the energy cap. -/
private theorem freeDual_le_of_secant_energies (F : Space → Space) (y Z : Space) (B : ℝ)
    (pass : ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      ‖y‖^2 * ‖transposeApply (secantMap F y h) Z‖^2 ≤ B) :
    ‖y‖^2 * ‖transposeApply (fderiv ℝ F y) Z‖^2 ≤ B := by
  by_cases hd : DifferentiableAt ℝ F y
  · have step (j : Fin 3) : Tendsto (fun h => (secantMap F y h) (unitVector j)) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ F y (unitVector j))) := by
      simp only [secantMap_basis]
      exact (hd.hasFDerivAt.hasLineDerivAt (unitVector j)).tendsto_slope_zero_right
    have each (j : Fin 3) :
        Tendsto (fun h => inner ℝ ((secantMap F y h) (unitVector j)) Z • unitVector j) (𝓝[>] (0 : ℝ))
          (𝓝 (inner ℝ (fderiv ℝ F y (unitVector j)) Z • unitVector j)) := by
      have c : Continuous (fun A : Space => inner ℝ A Z • unitVector j) := by fun_prop
      exact c.continuousAt.tendsto.comp (step j)
    have vector : Tendsto (fun h => transposeApply (secantMap F y h) Z) (𝓝[>] (0 : ℝ))
        (𝓝 (transposeApply (fderiv ℝ F y) Z)) :=
      tendsto_finsetSum Finset.univ fun j _ => each j
    let : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
    apply le_of_tendsto ((vector.norm.pow 2).const_mul (‖y‖^2))
    have upper : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, upper] with h hl hu
    exact pass h ⟨hl,hu⟩
  · have hb : 0 ≤ B :=
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (pass (1/2) (by norm_num))
    simpa [fderiv_zero_of_not_differentiableAt hd, transposeApply] using hb

/-- The two packed field samplers give the exact free-dual quadratic density:
the tangent secants are evaluated at the physical point and the three
displaced points, and the adjoint value is the one at the physical point. -/
theorem freeDual_le_of_packed_secants (f z : TensorMap [P,R0,Vec 3] [Vec 3]) (w : Tensor P)
    (σ : ℝ) (F Z : Space → Space) (y : Space) (B : ℝ)
    (f_eval : ∀ x, f.eval (fieldPoint w σ x) = .cons (vectorTensor (F x)) .nil)
    (z_eval : z.eval (fieldPoint w σ y) = .cons (vectorTensor (Z y)) .nil)
    (pass : ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      (freeDualDensity.eval ((.cons (vectorTensor y) .nil : Tuple Tensor [Vec 3]).append
        (((fieldSecants f).eval (secantQuery w σ y h)).append (z.eval (fieldPoint w σ y))))).get
        .here (fun i => Fin.elim0 i) ≤ B) :
    ‖y‖^2 * ‖transposeApply (fderiv ℝ F y) (Z y)‖^2 ≤ B := by
  apply freeDual_le_of_secant_energies
  intro h hh
  have test := pass h hh
  have secants : (fieldSecants f).eval (secantQuery w σ y h) =
      .cons (matrixTensor (secantMap F y h)) .nil := by
    rw [fieldSecants_tuple_eval f w σ F y h f_eval]
    congr 1
    funext u
    exact (congrArg (fun x : Space => x (u 0)) (secantMap_basis F y h (u 1))).symm
  rw [z_eval, secants] at test
  simpa only [Tuple.append, freeDualDensity_eval] using test

/-- The validated radial envelope bounds the true free-dual density when the
same candidate's tangent samples pass the finite-secant comparison. -/
def freeEnergy_of_packed_secants
    (v : Tensor P) (layout : EnergyLayout P m k) (w : (energyCertificate layout).witness)
    (same : w.val = v) (S : Set (Fin k → ℝ)) (F : (Fin k → ℝ) → ℝ → Space → Space)
    (Z : ℝ → Space → Space)
    (f : (Fin k → ℝ) → TensorMap [P,R0,Vec 3] [Vec 3]) (z : TensorMap [P,R0,Vec 3] [Vec 3])
    (origin : vectorEntry (read layout.knots v) 0 = 0)
    (ordered : ∀ i < m+1, vectorEntry (read layout.knots v) i <
      vectorEntry (read layout.knots v) (i+1))
    (f_eval : ∀ q ∈ S, ∀ σ x, (f q).eval (fieldPoint v σ x) = .cons (vectorTensor (F q σ x)) .nil)
    (z_eval : ∀ σ y, z.eval (fieldPoint v σ y) = .cons (vectorTensor (Z σ y)) .nil)
    (pass : ∀ q ∈ S, ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      (freeDualDensity.eval ((.cons (vectorTensor y) .nil : Tuple Tensor [Vec 3]).append
        (((fieldSecants (f q)).eval (secantQuery v σ y h)).append (z.eval (fieldPoint v σ y))))).get
        .here (fun i => Fin.elim0 i) ≤ ‖sampleVector layout v q σ y‖^2) :
    EnergyChecks v m S (fun q σ y => ‖y‖^2 * ‖transposeApply (fderiv ℝ (F q σ) y) (Z σ y)‖^2)
      (cap layout v) := by
  refine ⟨layout, same ▸ w.property, origin, ordered, rfl, ?_⟩
  intro q hq σ hσ y
  exact freeDual_le_of_packed_secants (f q) z v σ (F q σ) (Z σ) y _
    (f_eval q hq σ) (z_eval σ y) (pass q hq σ hσ y)


end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
