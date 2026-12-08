import Auxiliary.FarFieldValues
import Auxiliary.FarFieldStrain
import Auxiliary.FarFieldVort

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis (cylPoint)
open TensorMap (pipeMaps_eval pairMaps_eval)
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
noncomputable section

def meanTable (s : Layout width n c e m) (w : Tensor (CVec width)) (p : ℝ × ℝ) : Tensor (CMat 3 3) :=
  (s.meanCoefficient.eval (planeInput w p)).get .here

def hessianTable (s : Layout width n c e m) (w : Tensor (CVec width)) (σ : ℝ) (y : Space) :
    Tensor DefectFields.H3 :=
  (s.hessian.eval (.cons w (.cons (scalar σ) (.cons (vector y) .nil)))).get .here

abbrev env (w : Tensor (CVec width)) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space)
    (v : Fin 3 → ℂ) (u : Space) : Tuple Tensor (Args width) :=
  .cons w (tests ε p σ θ seed v u)

private theorem planeQuery_eval (w : Tensor (CVec width)) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ)
    (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (planeQuery width).eval (env w ε p σ θ seed v u) = planeInput w p := rfl

theorem referenceArgs_eval (s : Layout width n c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    let y := cylPoint p.1 θ p.2
    (referenceArgs s).eval (env w ε p σ θ seed v u) =
      FarFieldStrain.referenceInputs s.shift (shiftTable s w) ((decode s w).strain.eval (decode s w).chart y) ε σ y seed := by
  intro y
  simp only [referenceArgs, pairMaps_eval, pipeMaps_eval, strainBound_eval, rotatedPoint_eval]
  change (s.reference.eval (.cons w .nil)).append
    (.cons (scalar ((decode s w).strain.eval (decode s w).chart y))
      (.cons (scalar ε) (.cons (scalar σ) (.cons (vector y) (.cons (vector seed) .nil))))) = _
  rw [singleton_eq (s.reference.eval _)]
  rfl

theorem meanArgs_eval (s : Layout width n c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (meanArgs s).eval (env w ε p σ θ seed v u) =
      .cons (meanTable s w p) (.cons (complexVector v)
        (.cons (scalar ((decode s w).meanGrad.eval (decode s w).chart (planePoint p)))
          (.cons (scalar ε) .nil))) := by
  simp only [meanArgs, pairMaps_eval, pipeMaps_eval, planeQuery_eval, meanValue_eval]
  rw [singleton_eq (s.meanCoefficient.eval _)]
  rfl

private theorem hessianQuery_eval (w : Tensor (CVec width)) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ)
    (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (hessianQuery width).eval (env w ε p σ θ seed v u) =
      .cons w (.cons (scalar σ) (.cons (vector (cylPoint p.1 θ p.2)) .nil)) := by
  rw [hessianQuery, pairMaps_eval, rotatedPoint_eval]
  rfl

theorem waveArgs_eval (s : Layout width n c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    let y := cylPoint p.1 θ p.2
    (waveArgs s).eval (env w ε p σ θ seed v u) =
      .cons (hessianTable s w σ y) (.cons (meanTable s w p)
        (.cons (scalar θ) (.cons (vector u)
          (.cons (scalar ((decode s w).waveGrad.eval (decode s w).chart y)) (.cons (scalar ε) .nil))))) := by
  intro y
  simp only [waveArgs, pairMaps_eval, pipeMaps_eval, planeQuery_eval, hessianQuery_eval, waveBound_eval]
  rw [singleton_eq (s.hessian.eval _), singleton_eq (s.meanCoefficient.eval _)]
  rfl

private theorem signs_eval (a b d l ε : ℝ) :
    signs.eval (.cons (scalar a) (.cons (scalar b) (.cons (scalar d) (.cons (scalar l) (.cons (scalar ε) .nil))))) =
      .cons (scalar (a+ε)) (.cons (scalar (b+ε)) (.cons (scalar (d+ε)) (.cons (scalar l) .nil))) := by
  simp only [signs, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, selectTensors, sumPositions, Expr.eval, Tuple.get, lookup]
  simp [Coord, scalar]
  exact ⟨rfl,rfl,rfl⟩

private theorem slack_eval (w : Tensor (CVec width)) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ)
    (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (slackArg width).eval (env w ε p σ θ seed v u) = .cons (scalar ε) .nil := rfl

attribute [local irreducible] TensorMap.eval signArgs signs

theorem sign_margins (s : Layout width n c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space)
    (h : allPositive [[],[],[],[]] (((signArgs s).pipeMaps signs).eval (env w ε p σ θ seed v u))) :
    let B := decode s w
    (0 < B.strain.eval B.chart (cylPoint p.1 θ p.2) + ε) ∧
    (0 < B.meanGrad.eval B.chart (planePoint p) + ε) ∧
    (0 < B.waveGrad.eval B.chart (planePoint p) + ε) ∧ 0 < lengthAt s w p := by
  intro B
  simp only [pipeMaps_eval, signArgs, pairMaps_eval, strainBound_eval, meanValue_eval, planeQuery_eval,
    planeBound_eval s, slack_eval, Tuple.append] at h
  change allPositive [[],[],[],[]] (signs.eval
    (.cons (scalar (B.strain.eval B.chart (cylPoint p.1 θ p.2)))
      (.cons (scalar (B.meanGrad.eval B.chart (planePoint p)))
        (.cons (scalar (B.waveGrad.eval B.chart (planePoint p))) (.cons (scalar (lengthAt s w p)) (.cons (scalar ε) .nil)))))) at h
  rw [signs_eval] at h
  exact ⟨h.1 scalarCoord, h.2.1 scalarCoord, h.2.2.1 scalarCoord, h.2.2.2.1 scalarCoord⟩

end
end AlpogeBuckmaster.Translation.FarField
