import Certificate.CartesianChartJet
import Translation.CartesianPhaseJet

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open PressureShape
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot restrictIndex from NumericalCertificates.DSL
noncomputable section

private theorem inner_unit (y : Space) (i : Fin 3) :
    inner ℝ y (unitVector i) = y i := by
  simpa only [EuclideanSpace.basisFun_apply,unitVector] using EuclideanSpace.inner_basisFun_real (Fin 3) y i

private theorem unit_coord (i j : Fin 3) : unitVector i j = if i = j then 1 else 0 := by
  simp [unitVector,PiLp.single_apply,eq_comm]

private def gate (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_flip (a b : ℤ) : gate a b = gate b a := by
  simp only [gate,sub_eq_zero,eq_comm (a := a) (b := b)]

private theorem single (a : ℝ) : (∑ _ : Coord [], a) = a := by simp [Coord]

private theorem pick (f : Coord [3] → ℝ) (j : Fin 3) :
    (∑ u : Coord [3], f u * gate (u 0).val j.val) = f (vecCoord j) := by
  simpa only [gate,mul_comm] using sum_delta_vector_fin f j

private theorem inputGate (j : Fin 3) : gate j.val 2 = (if j = 2 then 1 else 0) := by
  exact PlaneJoins.gate_real_fin j (2 : Fin 3)

local macro "expand_cartesian_map" : tactic =>
  `(tactic| simp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, selectTensors, Tuple.get, sumPositions, lookup, Expr.eval,
    restrictIndex, indexEq, Expr.fromInteger])

set_option maxHeartbeats 300000 in
/-- The finite map computes the three Cartesian directions simultaneously,
with the angle derivative expressed directly in the normalized plane. -/
theorem cartesianChartJet_eval (P : ShapeParams) (y : Space) :
    (cartesianChartJet.eval (.cons (ShiftEnclosure.vectorTensor y)
      (.cons (fun _ => ‖y‖) (.cons (fun _ => P.chartLength) .nil)))) =
      .cons (fun j => inner ℝ y (unitVector (j 0))/‖y‖^2)
        (.cons (fun j => radialChartDirectional P y (unitVector (j 0)))
          (.cons (fun j => heightChartDirectional y (unitVector (j 0)))
            (.cons (fun j => angularDirectional y (unitVector (j 0))) .nil))) := by
  let env : Tuple Tensor [Vec 3,R0,R0] := .cons (ShiftEnclosure.vectorTensor y)
    (.cons (fun _ => ‖y‖) (.cons (fun _ => P.chartLength) .nil))
  let r := ‖y‖
  let L := P.chartLength
  have a : cartesianLogRadius.eval env = .cons (fun j => inner ℝ y (unitVector (j 0))/r^2) .nil := by
    let d (j : Coord [3]) : ℝ := ∑ u : Coord [3], ∑ _ : Coord [], y (u 0)/r^2*gate (j 0).val (u 0).val
    unfold cartesianLogRadius
    dsimp only [env]
    expand_cartesian_map
    change Tuple.cons (F := Tensor) (a := Vec 3) d .nil = _
    have eq (j : Coord [3]) : d j = inner ℝ y (unitVector (j 0))/r^2 := by
      simp only [d,single,gate_flip ((j 0).val : ℤ),pick,inner_unit]
      rfl
    rw [funext eq]
  have b : cartesianRadialChart.eval env = .cons (fun j => radialChartDirectional P y (unitVector (j 0))) .nil := by
    let d (j : Coord [3]) : ℝ := ∑ u : Coord [3], ∑ _ : Coord [], ∑ _ : Coord [],
      L*(y (u 0)/r)/(r+L)^2*gate (j 0).val (u 0).val
    unfold cartesianRadialChart
    dsimp only [env]
    expand_cartesian_map
    change Tuple.cons (F := Tensor) (a := Vec 3) d .nil = _
    have eq (j : Coord [3]) : d j = radialChartDirectional P y (unitVector (j 0)) := by
      simp only [d,single,gate_flip ((j 0).val : ℤ),pick,radialChartDirectional,inner_unit]
      rfl
    rw [funext eq]
  have c : cartesianHeightChart.eval env = .cons (fun j => heightChartDirectional y (unitVector (j 0))) .nil := by
    let z : ℝ := ∑ u : Coord [3], gate (u 0).val 2*y (u 0)
    let d (j : Coord [3]) : ℝ := ∑ u : Coord [3], ∑ _ : Coord [], ∑ _ : Coord [],
      (gate (j 0).val 2*r-z*(y (u 0)/r))/r^2*gate (j 0).val (u 0).val
    unfold cartesianHeightChart
    dsimp only [env]
    expand_cartesian_map
    change Tuple.cons (F := Tensor) (a := Vec 3) d .nil = _
    have z_eq : z = y 2 := sum_delta_vector_fin (ShiftEnclosure.vectorTensor y) (2 : Fin 3)
    have eq (j : Coord [3]) : d j = heightChartDirectional y (unitVector (j 0)) := by
      simp only [d,single,gate_flip ((j 0).val : ℤ),pick,z_eq,heightChartDirectional,inner_unit,unit_coord,inputGate]
      rfl
    rw [funext eq]
  have d : cartesianAngularChart.eval env = .cons (fun j => angularDirectional y (unitVector (j 0))) .nil := by
    let sq : ℝ := ∑ u : Coord [3], (1-gate (u 0).val 2)*(y (u 0))^2
    let d (j : Coord [3]) : ℝ := ∑ u : Coord [3], ∑ _ : Coord [],
      (gate (j 0).val 1*gate (u 0).val 0-gate (j 0).val 0*gate (u 0).val 1)*y (u 0)/sq
    unfold cartesianAngularChart
    dsimp only [env]
    expand_cartesian_map
    change Tuple.cons (F := Tensor) (a := Vec 3) d .nil = _
    have sq_eq : sq = y 0^2+y 1^2 := by
      unfold sq
      rw [sumVector,Fin.sum_univ_three]
      norm_num [vecCoord,gate] <;> rfl
    have angle (j : Fin 3) :
        (∑ u : Coord [3], (gate j.val 1*gate (u 0).val 0-gate j.val 0*gate (u 0).val 1)*y (u 0)/sq) =
          angularDirectional y (unitVector j) := by
      rw [sumVector,Fin.sum_univ_three]
      fin_cases j <;> norm_num [angularDirectional,unit_coord,gate,vecCoord,sq_eq] <;> rfl
    have eq (j : Coord [3]) : d j = angularDirectional y (unitVector (j 0)) := by
      simp only [d,single,angle]
    rw [funext eq]
  change cartesianChartJet.eval env = _
  unfold cartesianChartJet
  rw [TensorMap.pairMaps_eval,TensorMap.pairMaps_eval,TensorMap.pairMaps_eval,a,b,c,d]
  rfl

end
end AlpogeBuckmaster.Translation.ProfileKey
