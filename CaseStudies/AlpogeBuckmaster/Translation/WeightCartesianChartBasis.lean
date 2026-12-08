import Certificate.WeightCartesianChartBasis
import Translation.CartesianChartHess
import Translation.FourierReferenceTensor
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell.GivenShape PressureShape ProfileKey
open ComplexNode.CoordinateEvaluation (gate gate_cast sum_gate_vec sum_scalar)
open private sumMaps_eval from Translation.FourierReferenceTensor
open private chartBasisQuery chartBasisScatter chartBasisTerm chartBasisFlat chartBasisMatrices
  ChartBasisArgs from Certificate.WeightCartesianChartBasis

noncomputable section

private abbrev chartIndex : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

private theorem chartIndex_val (i j : Fin 3) :
    (chartIndex (i,j)).val = 3*i.val+j.val := by
  change j.val+3*i.val = _
  omega

private theorem chartIndex_cast (i j : Fin 3) :
    ((chartIndex (i,j)).val : ℤ) = 3*(i.val : ℤ)+j.val := by
  exact_mod_cast chartIndex_val i j

private def chartBasisInputs (P : ShapeParams) (y : Space) :
    Tuple Tensor ChartBasisArgs :=
  .cons (ShiftEnclosure.vectorTensor y) (.cons (fun _ => ‖y‖) (.cons (fun _ => P.chartLength) .nil))

private theorem chartBasisQuery_eval (P : ShapeParams) (y : Space)
    (i j : Fin 3) :
    (chartBasisQuery i j).eval (chartBasisInputs P y) = .cons (ShiftEnclosure.vectorTensor y)
      (.cons (ShiftEnclosure.vectorTensor (unitVector i)) (.cons (ShiftEnclosure.vectorTensor (unitVector j))
        (.cons (fun _ => ‖y‖) (.cons (fun _ => P.chartLength) .nil)))) := by
  have basis (k : Fin 3) :
      (fun u : Coord [3] => (gate (u 0) k : ℝ)) = ShiftEnclosure.vectorTensor (unitVector k) := by
    funext u
    rw [gate_cast]
    simp [ShiftEnclosure.vectorTensor, unitVector, PiLp.single_apply, eq_comm]
  change Tuple.cons (F := Tensor) (a := Vec 3) (ShiftEnclosure.vectorTensor y)
    (.cons (a := Vec 3) (fun u => (gate (u 0) i : ℝ))
      (.cons (a := Vec 3) (fun u => (gate (u 0) j : ℝ))
        (.cons (a := R0) (fun _ => ‖y‖) (.cons (a := R0) (fun _ => P.chartLength) .nil)))) = _
  rw [basis i,basis j]

private theorem chartBasisTerm_eval (P : ShapeParams) (y : Space)
    (i j b d : Fin 3) :
    ((chartBasisTerm b d).eval (chartBasisInputs P y)).get .here (vecCoord (chartIndex (i,j))) =
      if (b,d) = (i,j) then
        ⟨radialChartMixed P y (unitVector b) (unitVector d),
          heightChartMixed y (unitVector b) (unitVector d)⟩ else 0 := by
  unfold chartBasisTerm
  rw [TensorMap.pipeMaps_eval,TensorMap.pipeMaps_eval,chartBasisQuery_eval,cartesianChartHess_eval]
  let a := radialChartMixed P y (unitVector b) (unitVector d)
  let c := heightChartMixed y (unitVector b) (unitVector d)
  let q := chartIndex (i,j)
  let r := chartIndex (b,d)
  change (∑ _ : Coord [], ∑ _ : Coord [], (⟨a,c⟩ : ℂ) *
    (((if (q.val : ℤ)-(3*b.val+d.val : ℕ)=0 then 1 else 0 : ℤ) : ℝ) : ℂ)) = _
  rw [sum_scalar,sum_scalar,← show (r.val : ℤ) = (3*b.val+d.val : ℕ) by exact_mod_cast chartIndex_val b d]
  simp only [sub_eq_zero,Int.ofNat_inj,← Fin.ext_iff]
  have qeq : q = r ↔ (i,j) = (b,d) := chartIndex.apply_eq_iff_eq
  by_cases h : (b,d) = (i,j)
  · simp [h, qeq.mpr h.symm, a, c]
  · have hq : q ≠ r := fun e => h (qeq.mp e).symm
    simp [h,hq]

private theorem chartBasisFlat_eval (P : ShapeParams) (y : Space) (i j : Fin 3) :
    (chartBasisFlat.eval (chartBasisInputs P y)).get .here (vecCoord (chartIndex (i,j))) =
      ⟨radialChartMixed P y (unitVector i) (unitVector j), heightChartMixed y (unitVector i) (unitVector j)⟩ := by
  rw [chartBasisFlat,sumMaps_eval,List.map_ofFn,List.sum_ofFn,← chartIndex.sum_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, chartBasisTerm_eval]
  rw [Finset.sum_eq_single (i,j)]
  · simp
  · intro p _ hp
    exact ite_eq_right hp
  · simp

private theorem chartBasisMatrices_eval (v : Tensor (CVec 9)) :
    chartBasisMatrices.eval (.cons v .nil) =
      .cons (fun u => (v (vecCoord (chartIndex (u 0,u 1)))).re)
        (.cons (fun u => (v (vecCoord (chartIndex (u 0,u 1)))).im) .nil) := by
  have select (f : Coord [9] → ℝ) (u : Coord [3,3]) :
      (∑ a, f a * ((if 3*((u 0).val : ℤ)+(u 1).val-(a 0).val=0 then 1 else 0 : ℤ) : ℝ)) =
        f (vecCoord (chartIndex (u 0,u 1))) := by
    rw [← chartIndex_cast]
    exact sum_gate_vec f (chartIndex (u 0,u 1))
  change Tuple.cons (F := Tensor) (a := Mat 3 3)
    (fun u => ∑ a, (v a).re * ((if 3*((u 0).val : ℤ)+(u 1).val-(a 0).val=0 then 1 else 0 : ℤ) : ℝ))
    (.cons (a := Mat 3 3)
      (fun u => ∑ a, (v a).im * ((if 3*((u 0).val : ℤ)+(u 1).val-(a 0).val=0 then 1 else 0 : ℤ) : ℝ))
      .nil) = _
  simp only [select]

theorem chartSecondBasis_eval (P : ShapeParams) (y : Space) :
    chartSecondBasis.eval (.cons (ShiftEnclosure.vectorTensor y)
      (.cons (fun _ => ‖y‖) (.cons (fun _ => P.chartLength) .nil))) =
      .cons (fun i => radialChartMixed P y (unitVector (i 0)) (unitVector (i 1)))
        (.cons (fun i => heightChartMixed y (unitVector (i 0)) (unitVector (i 1))) .nil) := by
  let u := chartBasisFlat.eval (chartBasisInputs P y)
  have hs (a : Tuple Tensor [CVec 9]) : a = .cons (a.get .here) .nil := by
    cases a with | cons z r => cases r; rfl
  change chartSecondBasis.eval (chartBasisInputs P y) = _
  rw [chartSecondBasis,TensorMap.pipeMaps_eval]
  change chartBasisMatrices.eval u = _
  rw [hs u,chartBasisMatrices_eval]
  simp only [u,chartBasisFlat_eval]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
