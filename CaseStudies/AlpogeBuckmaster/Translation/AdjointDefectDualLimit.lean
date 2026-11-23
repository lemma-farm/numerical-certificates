import Certificate.AdjointDefectDualLimit
import Translation.AdjointDefectEnergyAE
import Translation.AdjointDefectDensity

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect MeasureTheory Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 650000

def radialSecantArgs (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space) (h : ℝ) :
    Tuple Tensor (ParameterSecantQuery P k) :=
  (sampleArgs w q σ y).append (.cons (fun _ => h) .nil)

def radialSecantSample (program : TensorMap (ParameterSecantQuery P k) [Vec 3])
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space) (h : ℝ) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => (program.eval (radialSecantArgs w q σ y h)).get .here (vecCoord i))

private theorem radialSecantSample_measurable
    (program : TensorMap (ParameterSecantQuery P k) [Vec 3]) (w : Tensor P) (q : Fin k → ℝ) (h : ℝ) :
    Measurable (fun p : ℝ × Space => radialSecantSample program w q p.1 p.2 h) := by
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  apply measurable_pi_iff.mpr
  intro i
  apply program.measurable_eval_at (fun p : ℝ × Space => radialSecantArgs w q p.1 p.2 h) _ .here (vecCoord i)
  intro t slot u
  cases slot with
  | here => exact measurable_const
  | next slot =>
    cases slot with
    | here => exact measurable_const
    | next slot =>
      cases slot with
      | here => exact measurable_fst
      | next slot =>
        cases slot with
        | here =>
          exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (u 0)).measurable.comp measurable_snd
        | next slot =>
          cases slot with
          | here => exact measurable_const
          | next impossible => nomatch impossible

/-- If the finite raw samples converge on a common full-volume set for
every time, their spacetime limit is almost everywhere strongly measurable. -/
theorem radialSecantLimit_measurable
    (program : TensorMap (ParameterSecantQuery P k) [Vec 3]) (w : Tensor P) (q : Fin k → ℝ)
    (F : ℝ → Space → Space)
    (limit : ∀ᵐ y : Space ∂volume, ∀ σ, Tendsto (radialSecantSample program w q σ y)
      (𝓝[>] (0 : ℝ)) (𝓝 (F σ y))) :
    AEStronglyMeasurable (Function.uncurry F) volume := by
  let : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
    (f := fun h p => radialSecantSample program w q p.1 p.2 h)
    (fun h => (radialSecantSample_measurable program w q h).aestronglyMeasurable)
  have common : ∀ᵐ p : ℝ × Space ∂volume, ∀ σ, Tendsto (radialSecantSample program w q σ p.2)
      (𝓝[>] (0 : ℝ)) (𝓝 (F σ p.2)) :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space))).tendsto_ae.eventually limit
  exact common.mono fun p hp => hp p.1

/-- The radial checks bound the squared norm of the actual paper residual
once the exact finite differences converge on a common full-volume set.
The factor two is the paper's weighted remainder normalization. -/
theorem dual_of_radial_secant_limits (layout : EnergyLayout P m k)
    (w : (energyCertificate layout).witness) (q : Fin k → ℝ)
    (program : TensorMap (ParameterSecantQuery P k) [Vec 3]) (F : ℝ → Space → Space)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < m+1, vectorEntry (read layout.knots w.val) i <
      vectorEntry (read layout.knots w.val) (i+1))
    (limit : ∀ᵐ y : Space ∂volume, ∀ σ, Tendsto (radialSecantSample program w.val q σ y)
      (𝓝[>] (0 : ℝ)) (𝓝 (F σ y)))
    (bound : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      ‖y‖^2 * ‖radialSecantSample program w.val q σ y h‖^2 ≤ ‖sampleVector layout w.val q σ y‖^2) :
    DualBounded F (2 * cap layout w.val) := by
  refine dual_of_weighted _ _ (mul_nonneg (by norm_num) (cap_nonneg layout w))
    (radialSecantLimit_measurable program w.val q F limit) ?_
  have half : (2 * cap layout w.val) / 2 = cap layout w.val := by ring
  rw [half]
  apply period_energy_ae layout w q _ origin ordered
  intro σ hσ
  filter_upwards [limit] with y hy
  let : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  apply le_of_tendsto (((hy σ).norm.pow 2).const_mul (‖y‖^2))
  have upper : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, upper] with h hl hu
  exact bound σ hσ y h ⟨hl,hu⟩

def radialSecantTestArgs (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space) (h ε : ℝ) :
    Tuple Tensor (ParameterSecantTest P k) :=
  (radialSecantArgs w q σ y h).append (.cons (fun _ => ε) .nil)

open ShiftEnclosure (vectorTensor normSq_eval)
open private sample_tensor from Auxiliary.AdjointDefectEnclosure
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL

private theorem tuple_one (xs : Tuple Tensor [Q]) : xs = .cons (xs.get .here) .nil := by
  cases xs with | cons _ tail =>
  cases tail
  rfl

private theorem radialSecantComparison_eval (M : Space) (d ε : ℝ) (o : Coord []) :
    (radialSecantComparison.eval (.cons (vectorTensor M) (.cons (fun _ => d)
      (.cons (fun _ => ε) .nil)))).get .here o = ‖M‖^2-d+ε := by
  let v : Tuple Tensor [Vec 3,R0,R0] :=
    .cons (vectorTensor M) (.cons (fun _ => d) (.cons (fun _ => ε) .nil))
  let m := (ShiftEnclosure.normSq (.here : Slot [Vec 3,R0,R0] _)).eval v
  have hn : m = fun _ => ‖M‖^2 := funext (normSq_eval _ v M (fun _ => rfl))
  rw [radialSecantComparison, TensorMap.pipeMaps_eval]
  have norm : radialSecantNorm.eval v =
      .cons (a := R0) m (.cons (fun _ => d) (.cons (fun _ => ε) .nil)) := rfl
  change (scalarSecantMargin.eval (radialSecantNorm.eval v)).get .here o = _
  rw [norm, hn]
  simp [scalarSecantMargin, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, sumPositions, selectTensors, HSub.hSub, Sub.sub, Expr.eval, lookup, Tuple.get]

attribute [local irreducible] radialSecantComparison weightedDensity

theorem radialSecantMargin_eval (layout : EnergyLayout P m k)
    (program : TensorMap (ParameterSecantQuery P k) [Vec 3]) (w : Tensor P)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) (h ε : ℝ) (o : Coord []) :
    ((radialSecantMargin layout program).eval (radialSecantTestArgs w q σ y h ε)).get .here o =
      ‖sampleVector layout w q σ y‖^2 - ‖y‖^2*‖radialSecantSample program w q σ y h‖^2 + ε := by
  let E := layout.sample.eval (sampleArgs w q σ y)
  let Q := program.eval (radialSecantArgs w q σ y h)
  let F := radialSecantSample program w q σ y h
  have eEval : E = .cons (vectorTensor (sampleVector layout w q σ y)) .nil :=
    (tuple_one E).trans (congrArg (fun a : Tensor (Vec 3) => Tuple.cons a .nil) (sample_tensor layout w q σ y))
  have qEval : Q = .cons (vectorTensor F) .nil := by
    refine (tuple_one Q).trans (congrArg (fun a : Tensor (Vec 3) => Tuple.cons a .nil) ?_)
    funext u
    have h : u = vecCoord (u 0) := by funext j; exact Fin.cases rfl (fun t => Fin.elim0 t) j
    exact congrArg (Q.get .here) h
  let D := weightedDensity.eval (.cons (vectorTensor y) (.cons (vectorTensor F) .nil))
  have dEval : D = .cons (fun _ => ‖y‖^2*‖F‖^2) .nil :=
    (tuple_one D).trans (congrArg (fun a : Tensor R0 => Tuple.cons a .nil) (funext (weightedDensity_eval y F)))
  simp only [radialSecantMargin, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (radialSecantComparison.eval (E.append
    ((weightedDensity.eval ((.cons (vectorTensor y) .nil : Tuple Tensor [Vec 3]).append Q)).append
      (.cons (a := R0) (fun _ => ε) .nil)))).get .here o = _
  rw [eEval, qEval]
  change (radialSecantComparison.eval ((.cons (vectorTensor (sampleVector layout w q σ y)) .nil :
    Tuple Tensor [Vec 3]).append (D.append (.cons (a := R0) (fun _ => ε) .nil)))).get .here o = _
  rw [dEval]
  exact radialSecantComparison_eval _ _ _ o

attribute [local irreducible] radialSecantMargin

theorem dual_of_radial_secant_checks (layout : EnergyLayout P m k)
    (w : (energyCertificate layout).witness) (q : Fin k → ℝ)
    (program : TensorMap (ParameterSecantQuery P k) [Vec 3]) (F : ℝ → Space → Space)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < m+1, vectorEntry (read layout.knots w.val) i <
      vectorEntry (read layout.knots w.val) (i+1))
    (limit : ∀ᵐ y : Space ∂volume, ∀ σ, Tendsto (radialSecantSample program w.val q σ y)
      (𝓝[>] (0 : ℝ)) (𝓝 (F σ y)))
    (pass : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      0 < ((radialSecantMargin layout program).eval (radialSecantTestArgs w.val q σ y h ε)).get
        .here (fun i => Fin.elim0 i)) :
    DualBounded F (2 * cap layout w.val) := by
  apply dual_of_radial_secant_limits layout w q program F origin ordered limit
  intro σ hσ y h hh
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε hε
  have hp := pass σ hσ y h hh ε hε
  rw [radialSecantMargin_eval] at hp
  exact hp


end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
