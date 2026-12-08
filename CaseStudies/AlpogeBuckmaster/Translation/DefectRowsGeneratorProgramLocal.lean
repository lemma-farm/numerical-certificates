import Certificate.DefectRowsGeneratorProgram
import Translation.PinCartesianQueries
import Translation.InstanceDataModelEvalPoly
import Translation.RowValues

namespace AlpogeBuckmaster.Translation.DefectRowsGeneratorProgram
open NumericalCertificates RealNode ComplexNode CellPolynomials
open PotentialEvaluation PinCartesian
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open private gate gate_fin from Auxiliary.RowGram
open private evaluateComponents from Certificate.InstanceDataModelEval
open private evaluateComponents_eval from Translation.InstanceDataModelEvalPoly
open private tuple_one from Translation.PotentialCylEval
open Classical
noncomputable section

theorem boxArgs_eval (s : RowFamily.Layout n) (K : Fin n) (w : Tensor (RowFamily.Data s))
    (σ : ℝ) (y : Space) :
    (boxArgs s K).eval (prepared w σ y) =
      boxPoint w (CellMesh.decodeBox (RowFamily.meshData s w) K) σ y := by
  let wall (j : Fin 4) : Tensor R0 := (CellRows.endpoint
    (.here : Slot [RowFamily.Data s] _) (CellMesh.wall K j)).eval (.cons w .nil)
  change Tuple.cons (F := Tensor) (a := RowFamily.Data s) w
    (.cons (a := R0) (wall 0) (.cons (a := R0) (wall 1) (.cons (a := R0) (wall 2)
    (.cons (a := R0) (wall 3) (.cons (a := R0) (fun _ => (pointPlane y).1)
    (.cons (a := R0) (fun _ => y 2) (.cons (a := PotentialEvaluation.C0) (fun _ => realCis (pointAngle y))
    (.cons (a := R0) (fun _ => σ) .nil)))))))) = _
  have hw (j : Fin 4) : wall j = fun _ => CellMesh.readWall (RowFamily.meshData s w) (CellMesh.wall K j) := by
    funext o
    rw [RowFamily.meshData_wall]
    apply congrArg (wall j)
    funext a
    exact Fin.elim0 a
  simp only [hw]
  rfl

private theorem selectTest_eval (a : Tensor (CellRows.Coeff tests d)) (t : Fin tests)
    (c : Fin 3) (p q : Fin (d+1)) :
    ((selectTest t d).eval (.cons a .nil)).get .here (Fin.cases c (pairCoord p q)) =
      a (coeffCoord t c p q) := by
  change (∑ u : Coord [tests,3,d+1,d+1],
    gate (u 0).val t.val * a u * gate c.val (u 1).val * gate p.val (u 2).val *
      gate q.val (u 3).val) = _
  rw [sumCoefficients]
  change (∑ j : Fin tests, ∑ v : Fin 3, ∑ i : Fin (d+1), ∑ l : Fin (d+1),
    gate j.val t.val * a (coeffCoord j v i l) * gate c.val v.val * gate p.val i.val *
      gate q.val l.val) = _
  simp [gate_fin, ite_mul, mul_ite]

/-- The selected test is the polynomial represented by that block and test index. -/
theorem localTest_eval (s : RowFamily.Layout n) (w : (RowFamily.certificate s).witness)
    (j : RowFamily.BlockId s) (t : Fin (RowFamily.block s j).tests)
    (B : CellBox) (σ : ℝ) (y : Space) (c : Fin 3) :
    let b := RowFamily.block s j
    ((localTest s b (RowFamily.blockOffset s j) t).eval (boxPoint w.val B σ y)).get .here
      (vecCoord c) =
    ((RowFamily.decodeRows s w.val).testField b.cell b.label t c).eval B ((pointPlane y).1, |y 2|) := by
  intro b
  let a := RowFamily.blockCoefficients s w.val j
  let coeff := (selectTest t b.degree).eval (.cons a .nil)
  simp only [localTest, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  have hz : (fun _ : Coord [] => ∑ _ : Coord [], Real.sqrt ((y 2)^2)) = fun _ => |y 2| := by
    simp [Real.sqrt_sq_eq_abs]
  change ((evaluateComponents 3 b.degree).eval (coeff.append
    (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁)
    (.cons (fun _ => B.z₂) (.cons (fun _ => (pointPlane y).1)
    (.cons (a := R0) (fun _ => ∑ _ : Coord [], Real.sqrt ((y 2)^2)) .nil)))))))).get .here
    (vecCoord c) = _
  rw [tuple_one coeff, hz]
  change ((evaluateComponents 3 b.degree).eval
    (.cons (coeff.get .here) (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂)
    (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) (.cons (fun _ => (pointPlane y).1)
    (.cons (a := R0) (fun _ => |y 2|) .nil)))))))).get .here (vecCoord c) = _
  rw [evaluateComponents_eval, RowFamily.representative_field s w j t c]
  unfold CellPoly.eval
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [show coeff.get .here (Fin.cases c (pairCoord p q)) = a (coeffCoord t c p q) from
      selectTest_eval a t c p q]
    rfl

end
end AlpogeBuckmaster.Translation.DefectRowsGeneratorProgram
