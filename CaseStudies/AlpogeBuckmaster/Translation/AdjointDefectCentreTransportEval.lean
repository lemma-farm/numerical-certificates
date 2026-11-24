import Certificate.AdjointDefectCentreSample
import Translation.AdjointDefectPotential
import Translation.DefectFields

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode DefectFields Breakdown Breakdown.AdjointDefect
open ShiftEnclosure (vectorTensor)
open private transport_step_eval kinetic_step_eval gate gate_eq sumScalar from Auxiliary.DefectFields
open private centreTransportStep kineticStep from Certificate.DefectFields
open private transportResult from Certificate.AdjointDefectCentre
open private to_vector_tuple from Translation.AdjointDefectPotential
open private clm_coord sum_coord inner_coord from Translation.DefectFieldsCoordinates
open private sumPositions from NumericalCertificates.Real
open private withVars restrictIndex scalarSlot from NumericalCertificates.DSL

noncomputable section
set_option maxHeartbeats 400000

private abbrev scalar (r : ℝ) : Tensor R0 := fun _ => r

private theorem transpose_coordinates (K : Space →L[ℝ] Space) (z : Space) (i : Fin 3) :
    transposeApply K z i = ∑ j : Fin 3, K (unitVector i) j * z j := by
  rw [transposeApply, sum_coord]
  simp only [PiLp.smul_apply, smul_eq_mul, unitVector, EuclideanSpace.single, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact inner_coord _ _

private def scalarCoordinate : Coord [] := fun j => Fin.elim0 j

private theorem transportResult_eval (f : Slot Γ R0) (z zt a b : Slot Γ V3)
    (env : Tuple Tensor Γ) (i : Fin 3) :
    (transportResult f z zt a b).eval env (vecCoord i) =
      -(env.get f scalarCoordinate) * env.get zt (vecCoord i) - env.get z (vecCoord i)
        - env.get a (vecCoord i) + env.get b (vecCoord i) := by
  trans ∑ o : Coord [], ∑ v : Coord [3], ∑ d : Coord [3], ∑ u : Coord [3], ∑ t : Coord [3],
    (-(env.get f o)*env.get zt d-env.get z v-env.get a u+env.get b t) *
      gate i (v 0)*gate i (d 0)*gate i (u 0)*gate i (t 0)
  · simp only [transportResult,withVars,restrictIndex,scalarSlot,indexEq,Expr.fromInteger,
      Step.eval,selectTensors,sumPositions]
    iterate 5 refine Finset.sum_congr rfl (fun _ _ => ?_)
    rfl
  have pick (o : Coord []) : env.get f o = env.get f scalarCoordinate :=
    congrArg (env.get f) (funext (fun j => Fin.elim0 j))
  simp_rw [pick, sumScalar, sumVector]
  change (∑ v : Fin 3, ∑ d : Fin 3, ∑ u : Fin 3, ∑ t : Fin 3,
    (-(env.get f scalarCoordinate)*env.get zt (vecCoord d)-env.get z (vecCoord v)-
      env.get a (vecCoord u)+env.get b (vecCoord t))*gate i v*gate i d*gate i u*gate i t) = _
  simp only [gate_eq,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

attribute [local irreducible] centreTransportStep kineticStep transportResult

private theorem paperTransport_coordinates (P : ℝ) (W Z : ℝ → Space → Space)
    (σ : ℝ) (y : Space) (i : Fin 3) :
    -(1/P)*timeDerivative Z σ y i-Z σ y i-
      (∑ l, fderiv ℝ (Z σ) y (unitVector l) i * (y l / 2 + W σ y l))+
      (∑ l, fderiv ℝ (W σ) y (unitVector i) l * Z σ y l) = adjointTransport P W Z σ y i := by
  simp only [adjointTransport, advectionShift, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have tg := transpose_coordinates (fderiv ℝ (W σ) y) (Z σ y) i
  have dy := clm_coord (fderiv ℝ (Z σ) y) y i
  have dw := clm_coord (fderiv ℝ (Z σ) y) (W σ y) i
  rw [tg, dy, dw]
  rw [Finset.sum_congr rfl (fun l _ => mul_add (fderiv ℝ (Z σ) y (unitVector l) i) _ _),
    Finset.sum_add_distrib]
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  ring

private theorem transport_tensor_coordinates (f : Tensor R0) (y z zt : Tensor V3)
    (jz : Tensor J3) (w : Tensor V3) (jw : Tensor J3) (i : Fin 3) :
    (centreTransport.eval (.cons f (.cons y (.cons z (.cons zt (.cons jz (.cons w (.cons jw .nil)))))))).get
      .here (vecCoord i) =
    -f scalarCoordinate * zt (vecCoord i) - z (vecCoord i) -
      (∑ j, jz (pairCoord i j) * (y (vecCoord j)/2+w (vecCoord j))) +
      (∑ j, jw (pairCoord j i) * z (vecCoord j)) := by
  let env : Tuple Tensor [R0,V3,V3,V3,J3,V3,J3] :=
    .cons f (.cons y (.cons z (.cons zt (.cons jz (.cons w (.cons jw .nil))))))
  let jzSlot : Slot [R0,V3,V3,V3,J3,V3,J3] J3 := .next (.next (.next (.next .here)))
  let ySlot : Slot [R0,V3,V3,V3,J3,V3,J3] V3 := .next .here
  let wSlot : Slot [R0,V3,V3,V3,J3,V3,J3] V3 := .next (.next (.next (.next (.next .here))))
  let a := (centreTransportStep jzSlot ySlot wSlot).eval env
  let jwSlot : Slot [R0,V3,V3,V3,J3,V3,J3] J3 := .next (.next (.next (.next (.next (.next .here)))))
  let zSlot : Slot [R0,V3,V3,V3,J3,V3,J3] V3 := .next (.next .here)
  let b := (kineticStep (.next jwSlot) (.next zSlot)).eval (.cons a env)
  let tSlot : Slot [R0,V3,V3,V3,J3,V3,J3] V3 := .next (.next (.next .here))
  calc
    _ = -f scalarCoordinate * zt (vecCoord i)-z (vecCoord i)-a (vecCoord i)+b (vecCoord i) :=
      transportResult_eval (.next (.next .here)) (.next (.next zSlot)) (.next (.next tSlot))
        (.next .here) .here (.cons b (.cons a env)) i
    _ = _ := by
      have drift : a (vecCoord i) =
          ∑ j, jz (pairCoord i j) * (y (vecCoord j)/2+w (vecCoord j)) :=
        transport_step_eval jzSlot ySlot wSlot env i
      have transpose : b (vecCoord i) = ∑ j, jw (pairCoord j i) * z (vecCoord j) :=
        kinetic_step_eval (.next jwSlot) (.next zSlot) (.cons a env) i
      rw [drift, transpose]

/-- The transport contraction agrees with the target adjoint equation's
phase derivative, drift, and transpose-Jacobian terms. -/
theorem centreTransport_eval (P : ℝ) (W Z : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    centreTransport.eval (.cons (scalar (1/P)) (.cons (vectorTensor y)
      (.cons (vectorTensor (Z σ y)) (.cons (vectorTensor (timeDerivative Z σ y))
        (.cons (matrixTensor (fderiv ℝ (Z σ) y)) (.cons (vectorTensor (W σ y))
          (.cons (matrixTensor (fderiv ℝ (W σ) y)) .nil))))))) =
      .cons (vectorTensor (adjointTransport P W Z σ y)) .nil := by
  apply to_vector_tuple
  intro i
  exact (transport_tensor_coordinates (scalar (1/P)) (vectorTensor y) (vectorTensor (Z σ y))
    (vectorTensor (timeDerivative Z σ y)) (matrixTensor (fderiv ℝ (Z σ) y)) (vectorTensor (W σ y))
    (matrixTensor (fderiv ℝ (W σ) y)) i).trans (paperTransport_coordinates P W Z σ y i)

theorem centreTransportSample_eval (r : AdjointDefectEntry k) (q : Fin k → ℝ)
    (σ : ℝ) (y : Space) (w : Tensor P) (freq : TensorMap (CentreQuery P k) [R0])
    (Z Zt : TensorMap (CentreQuery P k) [V3]) (DZ : TensorMap (CentreQuery P k) [J3])
    (W : TensorMap (CentreQuery P k) [V3]) (DW : TensorMap (CentreQuery P k) [J3]) :
    let x := sampleArgs w q σ y
    freq.eval x = .cons (fun _ => 1/r.centrePeriod) .nil →
    Z.eval x = .cons (vectorTensor (r.field σ y)) .nil →
    Zt.eval x = .cons (vectorTensor (timeDerivative r.field σ y)) .nil →
    DZ.eval x = .cons (matrixTensor (fderiv ℝ (r.field σ) y)) .nil →
    W.eval x = .cons (vectorTensor (r.centre q σ y)) .nil →
    DW.eval x = .cons (matrixTensor (fderiv ℝ (r.centre q σ) y)) .nil →
    (centreTransportSample freq Z Zt DZ W DW).eval x =
      .cons (vectorTensor (r.centreResidual q σ y)) .nil := by
  intro x hfreq hz hzt hdz hw hdw
  simp only [centreTransportSample, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
    hfreq, hz, hzt, hdz, hw, hdw]
  exact centreTransport_eval r.centrePeriod (r.centre q) r.field σ y

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
