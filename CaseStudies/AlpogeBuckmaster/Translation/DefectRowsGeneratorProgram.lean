import Translation.DefectRowsGeneratorProgramWave
import Translation.RealRowGramGenerators

namespace AlpogeBuckmaster.Translation.DefectRowsGeneratorProgram
open NumericalCertificates RealNode
open PotentialEvaluation PinCartesian
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open ShiftEnclosure (vectorTensor)
open RealRowGram (activeLabel reflectedTest scaledTest)
open private planeValue_scaled from Translation.RealRowGramGenerators
open private withReflection from Translation.DefectRowsGeneratorProgramWave
open private tuple_one from Translation.PotentialCylEval
open private sum_coord from Translation.DefectFieldsCoordinates
open Classical
noncomputable section

private theorem paper_generator (R : RowValues n rows) (box : Fin n → CellBox)
    (m : ℕ) (a : Fin rows) (σ : ℝ) (y : Space) :
    R.generatorField box m a σ y =
      if y ∈ (box (R.cellOf a)).solid then
        ∑ c : Fin 3, (labelPhase m (activeLabel R a (y 2)) σ (pointAngle y) *
          reflectedTest R box a c (pointPlane y).1 (y 2)).re • Breakdown.CertCell.frameUnit (pointAngle y) c
      else 0 := by
  unfold RowValues.generatorField CellVecField.field
  rw [Finset.sum_eq_single (R.cellOf a)]
  · by_cases h : y ∈ (box (R.cellOf a)).solid
    · rw [ite_eq_left h, Set.indicator_of_mem h]
      have hp (ι : ℤ × ℤ) (c : Fin 3) :
          (R.generator a).planeValue box (R.cellOf a) ι c (pointPlane y) =
            if ι = activeLabel R a (y 2) then reflectedTest R box a c (pointPlane y).1 (y 2) else 0 :=
        planeValue_scaled R box a c (pointPlane y).1 (y 2) ι
      simp_rw [hp]
      rw [Finset.sum_eq_single (activeLabel R a (y 2))]
      · simp
      · intro ι _ hι
        simp [hι]
      · intro bad
        exact (bad (by
          simp only [RowValues.generator, ite_true]
          unfold activeLabel
          split_ifs <;> simp)).elim
    · rw [ite_eq_right h, Set.indicator_of_notMem h]
  · intro K _ hK
    by_cases h : y ∈ (box K).solid
    · rw [Set.indicator_of_mem h]
      simp [RowValues.generator, hK]
    · exact Set.indicator_of_notMem h _
  · simp

private theorem polyScale_eval (P : CellPoly) (z : ℂ) (B : CellBox) (p : ℝ × ℝ) :
    (P.scale z).eval B p = z * P.eval B p := by
  unfold CellPoly.scale CellPoly.eval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

attribute [local irreducible] generatorEval evalSelected onCell

private theorem generatorEval_point (s : RowFamily.Layout n) (w : (RowFamily.certificate s).witness)
    (a : Fin (Fintype.card (RowFamily.RowIndex s))) (σ : ℝ) (y : Space) (i : Fin 3) :
    let rows := RowFamily.decodeRows s w.val
    let box := CellMesh.decodeBox (RowFamily.meshData s w.val)
    ((generatorEval s a).eval (sample w.val σ y)).get .here (vecCoord i) =
      rows.generatorField box s.azimuthOrder a σ y i := by
  intro rows box
  let row := RowFamily.row s a
  let b := RowFamily.block s row.1
  let t := row.2.1
  let part := row.2.2.val == 0
  simp only [generatorEval, evalSelected, TensorMap.pipeMaps_eval, prepare_eval, boxArgs_eval]
  change ((onCell s b (RowFamily.blockOffset s row.1) t part).eval
    (boxPoint w.val (box b.cell) σ y)).get .here (vecCoord i) = _
  rw [onCell_eval s w row.1 t part (box b.cell) σ y i]
  rw [paper_generator]
  have hb : rows.cellOf a = b.cell := rfl
  simp only [hb]
  by_cases hy : y ∈ (box b.cell).solid
  · simp only [hy, ite_true, sum_coord, PiLp.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro c _
    have htest : reflectedTest rows box a c (pointPlane y).1 (y 2) =
      (if 0 ≤ y 2 then 1 else (frameSign c : ℂ)) *
        (rowPartFactor part * (rows.testField b.cell b.label t c).eval (box b.cell)
          ((pointPlane y).1, |y 2|)) := by
      unfold reflectedTest scaledTest
      rw [polyScale_eval]
      rfl
    rw [htest]
    have hlabel : rows.labelOf a = b.label := rfl
    by_cases hz : 0 ≤ y 2
    · simp only [withReflection, activeLabel, hz, hlabel, ite_true, one_mul]
      rfl
    · have swap (f p a : ℂ) : f * p * a = p * (f * a) := by
        rw [mul_comm f p, mul_assoc]
      simp only [withReflection, activeLabel, hz, hlabel, ite_false, swap]
      rfl
  · simp [hy]

/-- The finite program returns the paper's Cartesian generator on every point.
Both closed walls and the zero-radius frame are evaluated with the paper's conventions. -/
theorem generatorEval_eq (s : RowFamily.Layout n) (w : (RowFamily.certificate s).witness)
    (a : Fin (Fintype.card (RowFamily.RowIndex s))) (σ : ℝ) (y : Space) :
    let rows := RowFamily.decodeRows s w.val
    let box := CellMesh.decodeBox (RowFamily.meshData s w.val)
    (generatorEval s a).eval (sample w.val σ y) =
      .cons (vectorTensor (rows.generatorField box s.azimuthOrder a σ y)) .nil := by
  intro rows box
  let output := (generatorEval s a).eval (sample w.val σ y)
  have coords : output.get .here = vectorTensor (rows.generatorField box s.azimuthOrder a σ y) := by
    funext u
    have eta : vecCoord (u 0) = u := by
      funext v
      exact Fin.cases rfl (fun k => Fin.elim0 k) v
    rw [← eta]
    exact generatorEval_point s w a σ y (u 0)
  exact (tuple_one output).trans (congrArg (fun v : Tensor (Vec 3) => Tuple.cons (F := Tensor) (a := Vec 3) v .nil) coords)

/-- Transport the exact generator evaluation through a view of the packed candidate. -/
theorem fromRowData_eval (s : RowFamily.Layout n) (source : TensorMap [P] [RowFamily.Data s])
    (raw : Tensor P) (w : (RowFamily.certificate s).witness)
    (packed : (source.eval (.cons raw .nil)).get .here = w.val)
    (a : Fin (Fintype.card (RowFamily.RowIndex s))) (σ : ℝ) (y : Space) :
    let rows := RowFamily.decodeRows s w.val
    let box := CellMesh.decodeBox (RowFamily.meshData s w.val)
    (fromRowData s source a).eval (sample raw σ y) =
      .cons (vectorTensor (rows.generatorField box s.azimuthOrder a σ y)) .nil := by
  intro rows box
  simp only [fromRowData, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (generatorEval s a).eval
    ((source.eval (.cons raw .nil)).append (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))) = _
  rw [tuple_one (source.eval (.cons raw .nil)), packed]
  exact generatorEval_eq s w a σ y

end
end AlpogeBuckmaster.Translation.DefectRowsGeneratorProgram
