import Translation.DefectRowsGeneratorProgramLocal
import Translation.FiniteMatrixMaps
import Translation.InstanceDataModelEvalFrame

namespace AlpogeBuckmaster.Translation.DefectRowsGeneratorProgram
open NumericalCertificates RealNode ComplexNode
open PotentialEvaluation PinCartesian
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open InstanceModel (phaseValue_eval rotateVec_eval)
open private coordGate coordGate_eq from Translation.FiniteMatrixMaps
open private scalar_sum from Translation.PotentialCoordinates
open private upper_eq from Translation.InstanceDataModelEvalPoint
open private tuple_one scalar_one from Translation.PotentialCylEval
open private rotateVec from Certificate.InstanceDataModelEval
open Classical
noncomputable section

private def withReflection (up down : ℂ) (z : ℝ) (c : Fin 3) : ℂ :=
  if 0 ≤ z then up else (frameSign c : ℂ) * down

private theorem waveParts_eval (realPart : Bool) (v : Tensor (CVec 3))
    (up down : ℂ) (z : ℝ) (c : Fin 3) :
    ((waveParts realPart).eval (.cons v (.cons (fun _ => up) (.cons (fun _ => down)
      (.cons (fun _ => z) .nil))))).get .here (vecCoord c) =
      (withReflection up down z c * (rowPartFactor realPart * v (vecCoord c))).re := by
  let h : ℝ := 1 - (Real.sqrt (z^2) - z) / (2 * Real.sqrt (z^2))
  let w (u : Coord [3]) :=
    ((h : ℂ) * up + (((1-h) * (2*coordGate c (0 : Fin 3)-1) : ℝ) : ℂ) * down) * v u
  have expanded :
      ((waveParts realPart).eval (.cons v (.cons (fun _ => up) (.cons (fun _ => down)
        (.cons (fun _ => z) .nil))))).get .here (vecCoord c) =
        ∑ u : Coord [3], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
          (if realPart then (w u).re else (w u).im) * coordGate c (u 0) := by
    cases realPart <;> rfl
  rw [expanded]
  simp only [scalar_sum, sumVector]
  change (∑ j : Fin 3, (if realPart then (w (vecCoord j)).re else (w (vecCoord j)).im) *
    coordGate c j) = _
  simp only [coordGate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hr : 2 * coordGate c (0 : Fin 3) - 1 = frameSign c := by
    by_cases hc : c = 0 <;> norm_num [coordGate_eq, frameSign, hc]
  have phase : (h : ℂ) * up + (((1-h) * frameSign c : ℝ) : ℂ) * down =
      withReflection up down z c := by
    simp only [h, Real.sqrt_sq_eq_abs, upper_eq]
    by_cases hz : 0 ≤ z <;> simp [withReflection, hz]
  unfold w
  rw [hr, phase]
  generalize withReflection up down z c = q
  generalize v (vecCoord c) = a
  cases realPart
  · change (q * a).im = (q * (-Complex.I * a)).re
    rw [← mul_assoc, mul_comm q (-Complex.I), mul_assoc]
    simp [Complex.mul_re]
  · change (q * a).re = (q * (1 * a)).re
    rw [one_mul]

private theorem maskVector_eval (v : Tensor (Vec 3)) (mask : ℝ) (c : Fin 3) :
    (maskVector.eval (.cons v (.cons (fun _ => mask) .nil))).get .here (vecCoord c) =
      mask * v (vecCoord c) := by
  change (∑ u : Coord [3], ∑ _ : Coord [], mask * v u * coordGate c (u 0)) = _
  simp only [scalar_sum, sumVector]
  change (∑ j : Fin 3, mask * v (vecCoord j) * coordGate c j) = _
  simp [coordGate_eq, mul_ite]

private theorem rowWave_eval (s : RowFamily.Layout n) (w : (RowFamily.certificate s).witness)
    (j : RowFamily.BlockId s) (t : Fin (RowFamily.block s j).tests) (realPart : Bool)
    (B : CellBox) (σ : ℝ) (y : Space) (c : Fin 3) :
    let b := RowFamily.block s j
    ((rowWave s b (RowFamily.blockOffset s j) t realPart).eval (boxPoint w.val B σ y)).get .here
      (vecCoord c) =
      (withReflection (labelPhase s.azimuthOrder b.label σ (pointAngle y))
        (labelPhase s.azimuthOrder (labelFlip b.label) σ (pointAngle y)) (y 2) c *
        (rowPartFactor realPart * ((RowFamily.decodeRows s w.val).testField b.cell b.label t c).eval
          B ((pointPlane y).1, |y 2|))).re := by
  intro b
  let env := boxPoint w.val B σ y
  let v := ((localTest s b (RowFamily.blockOffset s j) t).eval env).get .here
  let θ := pointAngle y
  let up := labelPhase s.azimuthOrder b.label σ θ
  let down := labelPhase s.azimuthOrder (labelFlip b.label) σ θ
  have phase (ι : CellMesh.Key) :
      (InstanceModel.phaseValue s.azimuthOrder ι).eval ((phaseArgs s).eval env) =
        .cons (fun _ => labelPhase s.azimuthOrder ι σ θ) .nil := by
    change (InstanceModel.phaseValue s.azimuthOrder ι).eval
      (.cons (fun _ => realCis θ) (.cons (fun _ => σ) .nil)) = _
    rw [realCis_eq, phaseValue_eval]
  simp only [rowWave, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change ((waveParts realPart).eval
    (((localTest s b (RowFamily.blockOffset s j) t).eval env).append
      (((InstanceModel.phaseValue s.azimuthOrder b.label).eval ((phaseArgs s).eval env)).append
      (((InstanceModel.phaseValue s.azimuthOrder (labelFlip b.label)).eval ((phaseArgs s).eval env)).append
        (.cons (a := R0) (fun _ => y 2) .nil))))).get .here (vecCoord c) = _
  rw [phase, phase, tuple_one ((localTest s b (RowFamily.blockOffset s j) t).eval env)]
  change ((waveParts realPart).eval (.cons v (.cons (fun _ => up) (.cons (fun _ => down)
    (.cons (fun _ => y 2) .nil))))).get .here (vecCoord c) = _
  rw [waveParts_eval]
  rw [show v (vecCoord c) =
    ((RowFamily.decodeRows s w.val).testField b.cell b.label t c).eval B ((pointPlane y).1, |y 2|)
    from localTest_eval s w j t B σ y c]

/-- Cartesian evaluation on one cell with the actual solid's closed boundary convention. -/
theorem onCell_eval (s : RowFamily.Layout n) (w : (RowFamily.certificate s).witness)
    (j : RowFamily.BlockId s) (t : Fin (RowFamily.block s j).tests) (realPart : Bool)
    (B : CellBox) (σ : ℝ) (y : Space) (a : Fin 3) :
    let b := RowFamily.block s j
    ((onCell s b (RowFamily.blockOffset s j) t realPart).eval (boxPoint w.val B σ y)).get .here
      (vecCoord a) =
      if y ∈ B.solid then ∑ c : Fin 3,
        (withReflection (labelPhase s.azimuthOrder b.label σ (pointAngle y))
          (labelPhase s.azimuthOrder (labelFlip b.label) σ (pointAngle y)) (y 2) c *
          (rowPartFactor realPart * ((RowFamily.decodeRows s w.val).testField b.cell b.label t c).eval
            B ((pointPlane y).1, |y 2|))).re * Breakdown.CertCell.frameUnit (pointAngle y) c a
      else 0 := by
  intro b
  let env := boxPoint w.val B σ y
  let waves := (rowWave s b (RowFamily.blockOffset s j) t realPart).eval env
  let θ := pointAngle y
  let rot := rotateVec.eval (.cons (waves.get .here) (.cons (fun _ => realCis θ) .nil))
  let gate := if y ∈ B.solid then (1 : ℝ) else 0
  let walls : Tuple Tensor [R0,R0,R0,R0,R0,R0] := .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂)
    (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) (.cons (fun _ => (pointPlane y).1)
      (.cons (fun _ => y 2) .nil)))))
  have hgate : solidGate.eval walls = .cons (fun _ => gate) .nil :=
    scalar_one _ _ (solidGate_eval B y)
  simp only [onCell, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (maskVector.eval
    ((rotateVec.eval (waves.append (.cons (fun _ => realCis θ) .nil))).append
      (solidGate.eval walls))).get .here (vecCoord a) = _
  rw [tuple_one waves, hgate]
  change (maskVector.eval (rot.append (.cons (fun _ => gate) .nil))).get .here (vecCoord a) = _
  rw [tuple_one rot]
  change (maskVector.eval (.cons (rot.get .here) (.cons (fun _ => gate) .nil))).get .here (vecCoord a) = _
  rw [maskVector_eval]
  by_cases hy : y ∈ B.solid
  · simp only [gate, hy, ite_true, one_mul]
    change (rotateVec.eval (.cons (waves.get .here) (.cons (fun _ => realCis θ) .nil))).get .here
      (vecCoord a) = _
    rw [show (fun _ : Coord [] => realCis θ) = fun _ => Complex.exp ((θ : ℂ)*Complex.I)
      from funext fun _ => realCis_eq θ, rotateVec_eval]
    exact Finset.sum_congr rfl fun c _ => congrArg (· * Breakdown.CertCell.frameUnit θ c a) (rowWave_eval s w j t realPart B σ y c)
  · simp [gate, hy]

end
end AlpogeBuckmaster.Translation.DefectRowsGeneratorProgram
