import Auxiliary.FarFieldChecks
import Translation.ChartBoundEvaluation

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis (cylPoint)
open WeightEnclosure (ChartBoundLayout decodeChartBound decodeWeights chartBoundInput_eval)
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

def decode (s : Layout width n c e m) (w : Tensor (CVec width)) : Assembly.FarFieldValueSets where
  chart := (decodeWeights s.weights w).chart
  strain := decodeChartBound s.strain w
  meanGrad := decodeChartBound s.meanGrad w
  waveGrad := decodeChartBound s.waveGrad w

def lengthAt (s : Layout width n c e m) (w : Tensor (CVec width)) (p : ℝ × ℝ) : ℝ :=
  (decodeChartBound s.length w).eval (decode s w).chart (planePoint p)

/-- The paper's exterior charge fields use the same scalar bounds for every mode. -/
def exteriorCharges (s : Layout width n c e m) (w : Tensor (CVec width)) : ModeCharges where
  curl _ p := (decode s w).strain.eval (decode s w).chart (planePoint p)
  product _ p := (decode s w).meanGrad.eval (decode s w).chart (planePoint p)
  gradient _ p := (decode s w).waveGrad.eval (decode s w).chart (planePoint p)
  length _ := lengthAt s w

def withExteriorCharges (s : Layout width n c e m) (w : Tensor (CVec width))
    (D : CellLayerData k C e m) : CellLayerData k C e m :=
  { D with charges := fun
    | none => exteriorCharges s w
    | some i => D.charges (some i) }

def planeInput {T : TensorTy} (w : Tensor T) (p : ℝ × ℝ) : Tuple Tensor [T, R0, R0] :=
  .cons w (.cons (scalar p.1) (.cons (scalar p.2) .nil))

theorem planePointMap_eval {T : TensorTy} (w : Tensor T) (p : ℝ × ℝ) :
    (planePointMap T).eval (planeInput w p) = .cons (vector (planePoint p)) .nil := by
  unfold planePointMap
  rw [pipeMaps_eval]
  change cylindricalPoint.eval (.cons (scalar p.1) (.cons (scalar p.2) (.cons (scalar 0) .nil))) = _
  exact cylindricalPoint_eval p.1 p.2 0

theorem planeBound_eval (s : Layout width n c e m) (b : ChartBoundLayout width)
    (w : Tensor (CVec width)) (p : ℝ × ℝ) :
    (planeBound s.weights.length b).eval (planeInput w p) =
      .cons (scalar ((decodeChartBound b w).eval (decode s w).chart (planePoint p))) .nil := by
  unfold planeBound
  rw [pipeMaps_eval, pairMaps_eval, planePointMap_eval]
  change (WeightEnclosure.chartBoundInput s.weights.length b).eval
    (.cons w (.cons (vector (planePoint p)) .nil)) = _
  exact chartBoundInput_eval s.weights.length b w (planePoint p) (decode s w).chart rfl

theorem rotatedPoint_eval (w : Tensor (CVec width)) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ)
    (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (rotatedPoint width).eval (.cons w (tests ε p σ θ seed v u)) =
      .cons (vector (cylPoint p.1 θ p.2)) .nil := by
  unfold rotatedPoint
  rw [pipeMaps_eval]
  change cylindricalPoint.eval (.cons (scalar p.1) (.cons (scalar p.2) (.cons (scalar θ) .nil))) = _
  exact cylindricalPoint_eval p.1 p.2 θ

theorem strainBound_eval (s : Layout width n c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (strainBound s).eval (.cons w (tests ε p σ θ seed v u)) =
      .cons (scalar ((decode s w).strain.eval (decode s w).chart (cylPoint p.1 θ p.2))) .nil := by
  rw [strainBound, pipeMaps_eval, pairMaps_eval, rotatedPoint_eval]
  exact chartBoundInput_eval s.weights.length s.strain w (cylPoint p.1 θ p.2) (decode s w).chart rfl

theorem waveBound_eval (s : Layout width n c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (waveBound s).eval (.cons w (tests ε p σ θ seed v u)) =
      .cons (scalar ((decode s w).waveGrad.eval (decode s w).chart (cylPoint p.1 θ p.2))) .nil := by
  rw [waveBound, pipeMaps_eval, pairMaps_eval, rotatedPoint_eval]
  exact chartBoundInput_eval s.weights.length s.waveGrad w (cylPoint p.1 θ p.2) (decode s w).chart rfl

theorem meanValue_eval (s : Layout width n c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (meanValue s).eval (.cons w (tests ε p σ θ seed v u)) =
      .cons (scalar ((decode s w).meanGrad.eval (decode s w).chart (planePoint p))) .nil := by
  rw [meanValue, pipeMaps_eval]
  exact planeBound_eval s s.meanGrad w p

/-- This identity holds on the whole plane, so the mode-cover replay can
also use it to establish measurable exterior charges. -/
theorem exteriorCharges_eval (s : Layout width n c e m) (w : Tensor (CVec width))
    (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    (exteriorChargesMap s).eval (.cons w (.cons (fun _ => ι.1)
      (.cons (fun _ => ι.2) (.cons (scalar p.1) (.cons (scalar p.2) .nil))))) =
      .cons (scalar ((exteriorCharges s w).curl ι p)) (.cons (scalar ((exteriorCharges s w).product ι p))
        (.cons (scalar ((exteriorCharges s w).gradient ι p))
          (.cons (scalar ((exteriorCharges s w).length ι p)) .nil))) := by
  unfold exteriorChargesMap
  rw [pipeMaps_eval]
  change ((planeBound s.weights.length s.strain).pairMaps ((planeBound s.weights.length s.meanGrad).pairMaps
    ((planeBound s.weights.length s.waveGrad).pairMaps (planeBound s.weights.length s.length)))).eval
      (planeInput w p) = _
  simp only [pairMaps_eval, planeBound_eval s]
  rfl

end
end AlpogeBuckmaster.Translation.FarField
