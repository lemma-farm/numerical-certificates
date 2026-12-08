import Translation.CellReductionModelArguments

namespace AlpogeBuckmaster.Translation.CellReduction.Model
open NumericalCertificates RealNode DefectFields Breakdown Breakdown.CertCell Breakdown.CoerciveWeak
open CellCalculus (ownSolid)
open Breakdown.CellCert.CellAnalysis (cylPoint)
open Filter CellModelSplit
open scoped Topology
open private secantMap secantMap_basis from Translation.AdjointDefectFreeSecants
open private scalar_positive from Auxiliary.CellModelSplitChecks
open private clm_coord from Translation.DefectFieldsCoordinates
noncomputable section

private theorem secant_tendsto (F : Space → Space) (y : Space) (diff : DifferentiableAt ℝ F y) :
    Tendsto (secantMap F y) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ F y)) := by
  let operator : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] (Space →L[ℝ] Space) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  let A (h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    AdjointDefectEnclosure.secant F y h j i
  let G := fderiv ℝ F y
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => G (unitVector j) i
  have matrixLimit : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 M) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have step := (diff.hasFDerivAt.hasLineDerivAt (unitVector j)).tendsto_slope_zero_right
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt.tendsto.comp step
  have limit := (operator.toLinearMap.continuous_of_finiteDimensional).continuousAt.tendsto.comp matrixLimit
  have same : operator M = G := by
    have atBasis (j i : Fin 3) : operator M (unitVector j) i = G (unitVector j) i := by
      change (Matrix.toEuclideanLin M (unitVector j)) i = G (unitVector j) i
      simp [Matrix.toLpLin_apply, M, unitVector, EuclideanSpace.single]
    apply ContinuousLinearMap.ext
    intro x
    ext i
    rw [clm_coord, clm_coord G]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * x j) (atBasis j i)
  change Tendsto (secantMap F y) (𝓝[>] (0 : ℝ)) (𝓝 (operator M)) at limit
  rw [same] at limit
  exact limit

private theorem curl_continuous : Continuous (curlVec : (Space →L[ℝ] Space) → Space) := by
  have term (i : Fin 3) : Continuous (fun G : Space →L[ℝ] Space =>
      ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * G (unitVector j) l) := by
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ => continuous_const.mul ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) l).comp (ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous
  unfold curlVec
  exact continuous_finsetSum _ fun i _ => (term i).smul
    (continuous_const : Continuous (fun _ : Space →L[ℝ] Space => unitVector i))

private def symmetricPart (G : Space →L[ℝ] Space) : Space →L[ℝ] Space := (1/2 : ℝ) • (G+G.adjoint)

private theorem symmetric_continuous : Continuous symmetricPart := by
  unfold symmetricPart
  exact (continuous_id.add ContinuousLinearMap.adjoint.continuous).const_smul (1/2 : ℝ)

private theorem bound_of_limit {f : ℝ → ℝ} {a b : ℝ}
    (lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a)) (pass : ∀ h ∈ Set.Ioo (0:ℝ) 1, f h ≤ b) : a ≤ b := by
  let : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  apply le_of_tendsto lim
  have upper : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, upper] with h hlo hhi
  exact pass h ⟨hlo, hhi⟩

/-- The raw maps agree with the installed model and reference on the queried
cell. Spatial differentiability is used only to take the secant limit. -/
structure Agreement (D : CellLayerData k C e m) (s : Layout P D.mesh.count) (w : Tensor P) : Prop where
  box_eq : box s w = D.mesh.box
  error_eq : ∀ K, InstanceModel.errors s.model (CellReduction.read s.data w) K = D.modelErrors K
  model_eq : ∀ K σ y, y ∈ ownSolid D.mesh.box K → modelRead s w K σ y = modelValues D σ y
  velocity_eq : ∀ σ y, s.velocity.eval (AdjointDefectEnclosure.fieldPoint w σ y) =
    .cons (ShiftEnclosure.vectorTensor (D.given σ y)) .nil
  hessian_eq : ∀ K σ y, y ∈ ownSolid D.mesh.box K → s.hessian.eval (AdjointDefectEnclosure.fieldPoint w σ y) =
    .cons (FarFieldVort.hessianTensor (hessian (D.givenHess σ y))) .nil
  differentiable : ∀ K σ y, y ∈ ownSolid D.mesh.box K → DifferentiableAt ℝ (D.given σ) y

attribute [local irreducible] vectorError linearError vorticityError strainError vortGradientError
  marginsArgs modelRead velocityArgs vorticityArgs strainArgs gradientArgs testMargin

set_option maxHeartbeats 850000 in
theorem splitTests (D : CellLayerData k C e m) (s : Layout P D.mesh.count) (w : (certificate s).witness)
    (source : Agreement D s w.val) (K : Fin D.mesh.count) (σ : ℝ) (y : Space) (hy : y ∈ ownSolid D.mesh.box K)
    (u : Space) (h : ℝ) (hh : h ∈ Set.Ioo (0:ℝ) 1) (ε : ℝ) (he : 0 < ε) :
    allPositive [[]] (velocityAt D K σ y ε) ∧
    allPositive [[]] (vorticityError.eval (vorticityInputs (secantMap (D.given σ) y h)
      (D.model.vorticity.field D.mesh.box D.azimuthOrder σ y) (D.modelErrors K).vorticity ε)) ∧
    allPositive [[]] (strainError.eval (strainInputs (secantMap (D.given σ) y h)
      (D.model.strain.field D.mesh.box D.azimuthOrder σ y) u (D.modelErrors K).strain ε)) ∧
    allPositive [[]] (vortGradientAt D K σ y u ε) := by
  have own : y ∈ ownSolid (box s w.val) K := source.box_eq.symm ▸ hy
  have pass := tests_pass s w K ε σ y h u he hh
  simp only [tests, Region.inter_mem] at pass
  have m := marginsArgs_eval s w.val K ε σ (D.given σ) y h u _ (source.velocity_eq σ) (source.hessian_eq K σ y hy)
  rw [source.model_eq K σ y hy, source.error_eq K] at m
  have eval (a : TensorMap Values [R0]) (ha : (testMargin s K a).Mem w.val (modelTests ε σ y h u)) :=
    owned_margin s w.val K ε σ y h u own a ha
  have hv := eval _ pass.1
  have hc := eval _ pass.2.1
  have hs := eval _ pass.2.2.1
  have hg := eval _ pass.2.2.2
  simp only [m, TensorMap.pipeMaps_eval, velocityArgs_eval, vorticityArgs_eval, strainArgs_eval, gradientArgs_eval]
    at hv hc hs hg
  exact ⟨hv,hc,hs,hg⟩

/-- The one-sided matrix secants recover the full vorticity and strain bounds,
including points where a chart has more than one formula. -/
theorem checks_of_witness (D : CellLayerData k C e m) (s : Layout P D.mesh.count)
    (w : (certificate s).witness) (source : Agreement D s w.val) : CellModelSplit.Checks D := by
  have mid : (1/2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  refine ⟨fun K σ y hy ε he => (splitTests D s w source K σ y hy 0 _ mid ε he).1, ?_, ?_, ?_⟩
  · intro K σ y hy ε he
    let m := D.model.vorticity.field D.mesh.box D.azimuthOrder σ y
    let b := (D.modelErrors K).vorticity
    have lim := (curl_continuous.continuousAt.tendsto.comp
      (secant_tendsto (D.given σ) y (source.differentiable K σ y hy))).sub (tendsto_const_nhds (x := m))
    have le : ‖curlVec (fderiv ℝ (D.given σ) y) - m‖ ≤ b := bound_of_limit lim.norm fun h hh => by
      apply (vectorError_iff _ _ _).mp
      intro δ hd
      have tests := (splitTests D s w source K σ y hy 0 h hh δ hd).2.1
      rwa [vorticityError_eval] at tests
    rw [vorticityAt, vorticityError_eval]
    exact (vectorError_iff _ _ _).mpr le ε he
  · intro K σ y hy u ε he
    let m := D.model.strain.field D.mesh.box D.azimuthOrder σ y
    let b := (D.modelErrors K).strain
    have sym := symmetric_continuous.continuousAt.tendsto.comp
      (secant_tendsto (D.given σ) y (source.differentiable K σ y hy))
    have lim := ((ContinuousLinearMap.apply ℝ Space u).continuous.continuousAt.tendsto.comp sym).sub
      (tendsto_const_nhds (x := m u))
    have le : ‖symmetricPart (fderiv ℝ (D.given σ) y) u - m u‖ ≤ b * ‖u‖ :=
      bound_of_limit lim.norm fun h hh => sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 fun δ hd => by
        have tests := (splitTests D s w source K σ y hy u h hh δ hd).2.2.1
        rw [strainError_eval, scalar_positive, linearError_eval] at tests
        exact tests)
    rw [strainAt, strainError_eval, scalar_positive, linearError_eval]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr le) he
  · intro K
    exact Filter.Eventually.of_forall fun p σ θ hy u ε he =>
      (splitTests D s w source K σ (cylPoint p.1 θ p.2) hy u _ mid ε he).2.2.2

end
end AlpogeBuckmaster.Translation.CellReduction.Model
