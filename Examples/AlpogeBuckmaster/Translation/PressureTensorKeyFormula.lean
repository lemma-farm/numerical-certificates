import Translation.CartesianPhaseJet
import Translation.PressureTensorContract
import Translation.PressureTensorSum
import Translation.PressureTensorTime

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode ProfileKey
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (heightRatio weightPoly)
open private weightAt from Translation.PressureEvaluation
open private multiplier from Translation.PressureEvaluationDifferential
open private weightDirectional multiplierDirectional from Translation.PressureEvaluationGeometry
noncomputable section

private theorem weight_at (f : FieldLayout) (off : ℕ) (p : Tensor (Vec n)) (k : Fin f.count)
    (P : ShapeParams) (y : Space) :
    weightAt P (amplitudeAt f off p k) y =
      (pressureWeight (f.key k) (chartCoord P y) (heightRatio y) : ℂ) := by
  simp only [weightAt,weightPoly,amplitudeAt,pressureWeight,Complex.ofReal_mul]

private theorem weight_direction (f : FieldLayout) (off : ℕ) (p : Tensor (Vec n)) (k : Fin f.count)
    (P : ShapeParams) (y v : Space) :
    weightDirectional P (amplitudeAt f off p k) y v =
      pressureWeightT (f.key k) (chartCoord P y) (heightRatio y) * radialChartDirectional P y v +
      pressureWeightX (f.key k) (chartCoord P y) (heightRatio y) * heightChartDirectional y v := by
  simp only [weightDirectional,amplitudeAt,pressureWeightT,pressureWeightX]
  ring

/-- The weighted tensor contraction gives the decoded key value, time rate,
and directional formula along the three Cartesian basis vectors. -/
theorem contract_eq_key (f : FieldLayout) (off : ℕ) (p : Tensor (Vec n)) (k : Fin f.count)
    (P : ShapeParams) (σ : ℝ) (y : Space) (hL : 0 < P.chartLength) (order : P.azimuthOrder = azimuthOrder)
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    let t := chartCoord P y
    let x := heightRatio y
    let i := radialCell f off p t
    let j := heightCell f off p x
    let a := coefficients f off k p
    let K := (f.key k).paperKey
    let A := amplitudeAt f off p k
    contractResult (f.key k) (cellValue f a i j t x) (cellPartialT f a i j t x) (cellPartialX f a i j t x)
      (keyPhase P K σ y) (((f.key k).phaseIndex : ℝ) * phaseSlope P t) t x
      (fun j => inner ℝ y (unitVector (j 0))/‖y‖^2)
      (fun j => radialChartDirectional P y (unitVector (j 0)))
      (fun j => heightChartDirectional y (unitVector (j 0)))
      (fun j => angularDirectional y (unitVector (j 0))) =
    valueResult (pressureKeyValue P K A σ y).re (keyTime P K A σ y).re
      (fun l => (keyDirectionalFormula f off p k P σ y (unitVector (l 0))).re) := by
  intro t x i j a K A
  have wav : weightAt P A y = (pressureWeight (f.key k) t x : ℂ) := weight_at f off p k P y
  have spline : A.amp.evalHalf t x = cellValue f a i j t x := spline_eq_cellValue f off p k t x
  have value : pressureKeyValue P K A σ y = keyPhase P K σ y *
      ((pressureWeight (f.key k) t x : ℂ) * cellValue f a i j t x) := by
    change keyPhase P K σ y * (weightAt P A y * A.amp.evalHalf t x) = _
    rw [wav,spline]
  have time : labelTime K.label = 2 * (f.key k).timeLabel - (f.key k).azimuth := rfl
  have az : labelAzimuth P.azimuthOrder K.label = (azimuthOrder : ℤ) * (f.key k).azimuth := by
    rw [labelAzimuth,order]
    exact mul_comm _ _
  simp only [contractResult,valueResult,Tuple.cons.injEq]
  refine ⟨?_,?_,?_,trivial⟩
  · funext o
    rw [value]
    apply congrArg Complex.re
    ring
  · funext o
    rw [keyTime,wav,time]
    change Complex.re (_ * _) = Complex.re (_ * (↑(pressureWeight (f.key k) t x) * A.amp.evalHalf t x))
    rw [spline]
    apply congrArg Complex.re
    ring
  · funext l
    let v := unitVector (l 0)
    have phase := phaseDirectional_cartesian P K σ y v hL offAxis
    rw [az, show K.phaseIndex = (f.key k).phaseIndex from rfl] at phase
    change _ = Complex.re (keyDirectionalFormula f off p k P σ y v)
    unfold keyDirectionalFormula multiplierDirectional multiplier
    dsimp only
    rw [phase,wav,weight_direction]
    simp only [v, t, x, i, j, a, K, Complex.ofReal_add,Complex.ofReal_mul]
    apply congrArg Complex.re
    ring

end
end AlpogeBuckmaster.Translation.PressureShape
