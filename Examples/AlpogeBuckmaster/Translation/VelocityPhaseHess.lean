import Certificate.VelocityPhaseHess
import Translation.CartesianChartHess
import Translation.CartesianPhaseHess
import Translation.CartesianPhaseHessAnalytic

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode ShiftEnclosure Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open PressureShape
open private phaseHessValues phaseHessCartesian phaseHessLogRadius phaseHessAngular
  phaseHessChart phaseHessGeometry phaseHessRates from Certificate.VelocityPhaseHess
noncomputable section

attribute [local irreducible] cartesianPhaseHess cartesianPhaseRates cartesianChartHess
  cartesianAngularHess cartesianLogRadiusHess

/-- The finite phase program computes the value and successive Fréchet
derivatives of the paper's phase in the specified Cartesian directions. -/
theorem phaseHessProgram_eval (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y v w : Space) (st : ℝ)
    (hL : 0 < P.chartLength) (hphase : ContDiffAt ℝ 2 P.radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0)
    (hSlope : HasDerivAt (fun t => (κ.phaseIndex : ℝ) * phaseSlope P t) st (chartCoord P y)) :
    let z := keyPhase P κ σ y
    let s := (κ.phaseIndex : ℝ)*phaseSlope P (chartCoord P y)
    let env : Tuple Tensor PhaseHessInputs := .cons (fun _ => z) (.cons (fun _ => s)
      (.cons (fun _ => st) (.cons (vectorTensor y) (.cons (vectorTensor v) (.cons (vectorTensor w)
        (.cons (fun _ => ‖y‖) (.cons (fun _ => P.chartLength) .nil)))))))
    (phaseHessProgram (labelAzimuth P.azimuthOrder κ.label)).eval env =
      .cons (fun _ => z) (.cons (fun _ => fderiv ℝ (keyPhase P κ σ) y v)
        (.cons (fun _ => fderiv ℝ (keyPhase P κ σ) y w)
          (.cons (fun _ => fderiv ℝ (fun p => fderiv ℝ (keyPhase P κ σ) p w) y v) .nil))) := by
  intro z s env
  let m := labelAzimuth P.azimuthOrder κ.label
  let av := angularDirectional y v
  let aw := angularDirectional y w
  let avw := angularMixed y v w
  let lv := logRadiusDirectional y v
  let lw := logRadiusDirectional y w
  let lvw := logRadiusMixed y v w
  let tv := radialChartDirectional P y v
  let rates : Tuple Tensor [C0,R0,R0,R0,R0,R0,R0,R0,R0,R0] :=
    .cons (fun _ => z) (.cons (fun _ => s) (.cons (fun _ => st)
      (.cons (fun _ => av) (.cons (fun _ => aw) (.cons (fun _ => avw)
        (.cons (fun _ => lv) (.cons (fun _ => lw) (.cons (fun _ => lvw) (.cons (fun _ => tv) .nil)))))))))
  have geometry : phaseHessGeometry.eval env =
      .cons (fun _ => av) (.cons (fun _ => aw) (.cons (fun _ => avw) (.cons (fun _ => lv)
        (.cons (fun _ => lw) (.cons (fun _ => lvw) (.cons (fun _ => tv) .nil)))))) := by
    unfold phaseHessGeometry
    simp only [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    have a := cartesianAngularHess_eval y v w
    have l := cartesianLogRadiusHess_eval y v w
    have c := cartesianChartHess_eval P y v w
    change cartesianAngularHess.eval (phaseHessAngular.eval env) = _ at a
    change cartesianLogRadiusHess.eval (phaseHessLogRadius.eval env) = _ at l
    change cartesianChartHess.eval (phaseHessCartesian.eval env) = _ at c
    unfold phaseHessChart
    rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, a,l,c]
    rfl
  have inputs : (pairMaps phaseHessValues phaseHessGeometry).eval env = rates := by
    rw [TensorMap.pairMaps_eval,geometry]
    rfl
  unfold phaseHessProgram
  rw [TensorMap.pipeMaps_eval,inputs,TensorMap.pipeMaps_eval]
  have complexInputs : (phaseHessRates m).eval rates =
      .cons (fun _ => z) (.cons (fun _ => (m : ℝ)*av+s*lv)
        (.cons (fun _ => (m : ℝ)*aw+s*lw)
          (.cons (fun _ => (m : ℝ)*avw+s*lvw+st*tv*lw) .nil))) := by
    unfold phaseHessRates
    rw [TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
    have h := cartesianPhaseRates_eval m av aw avw lv lw lvw s st tv
    let ordered : Tuple Tensor [R0,R0,R0,R0,R0,R0,R0,R0,R0] :=
      .cons (fun _ => av) (.cons (fun _ => aw) (.cons (fun _ => avw)
        (.cons (fun _ => lv) (.cons (fun _ => lw) (.cons (fun _ => lvw)
          (.cons (fun _ => s) (.cons (fun _ => st) (.cons (fun _ => tv) .nil))))))))
    change Tuple.cons (F := Tensor) (a := C0) (fun _ => z)
      ((cartesianPhaseRates m).eval ordered) = _
    change (cartesianPhaseRates m).eval ordered = _ at h
    rw [h]
  change cartesianPhaseHess.eval ((phaseHessRates m).eval rates) = _
  rw [complexInputs,cartesianPhaseHess_eval]
  have hd := hphase.differentiableAt (by norm_num)
  rw [fderiv_keyPhase_rate _ _ _ _ v hL hd offAxis,
    fderiv_keyPhase_rate _ _ _ _ w hL hd offAxis,
    fderiv_keyPhase_mixed_rate _ _ _ _ _ _ st avw hL hphase offAxis hSlope
      (hasDerivAt_angularDirectional_line y v w offAxis)]
  rfl

end
end AlpogeBuckmaster.Translation.ProfileKey
