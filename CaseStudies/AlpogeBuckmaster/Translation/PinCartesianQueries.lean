import Certificate.PinCartesian
import Translation.PotentialCylEval
import Translation.InstanceDataModelEvalPoint

namespace AlpogeBuckmaster.Translation.PinCartesian

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open PotentialEvaluation Classical
open private tuple_one scalar_one from Translation.PotentialCylEval
open private upper_eq from Translation.InstanceDataModelEvalPoint
open private scalar_sum from Translation.PotentialCoordinates
noncomputable section

set_option maxHeartbeats 700000

def boxPoint (w : Tensor P) (B : CellBox) (σ : ℝ) (y : Space) :
    Tuple Tensor (BoxQuery P) :=
  .cons w (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂)
    (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) (.cons (fun _ => (pointPlane y).1)
    (.cons (fun _ => y 2) (.cons (fun _ => realCis (pointAngle y)) (.cons (fun _ => σ) .nil))))))))

theorem prepareCell_eval (s : PotentialEntry.Layout P n k) (w : Tensor P) (K : Fin n)
    (σ : ℝ) (y : Space) :
    (prepareCell s K).eval (prepared w σ y) = boxPoint w ((PotentialEntry.decodedMesh s w).box K) σ y := by
  let walls := PotentialEntry.read s.walls w
  simp only [prepareCell, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  rw [tuple_one (s.walls.eval _)]
  let wall (i : Fin 4) : Tensor R0 := (CellRows.endpoint (.here : Slot [CellMesh.Data n] _)
    (CellMesh.wall K i)).eval (.cons walls .nil)
  change Tuple.cons (F := Tensor) (a := P) w (.cons (a := R0) (wall 0) (.cons (a := R0) (wall 1) (.cons (a := R0) (wall 2) (.cons (a := R0) (wall 3)
    (.cons (a := R0) (fun _ => (pointPlane y).1) (.cons (a := R0) (fun _ => y 2)
    (.cons (a := C0) (fun _ => realCis (pointAngle y)) (.cons (a := R0) (fun _ => σ) .nil)))))))) = _
  have readWall (i : Fin 4) : wall i = fun _ => CellMesh.readWall walls (CellMesh.wall K i) :=
    funext (CellRows.endpoint_eval _ _ _)
  simp only [readWall]
  rfl

theorem solidGate_eval (B : CellBox) (y : Space) (o : Coord []) :
    (solidGate.eval (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁)
      (.cons (fun _ => B.z₂) (.cons (a := R0) (fun _ => (pointPlane y).1) (.cons (a := R0) (fun _ => y 2) .nil))))))).get
      .here o = if y ∈ B.solid then 1 else 0 := by
  let u (z : ℝ) := 1-(Real.sqrt (z^2)-z)/(2*Real.sqrt (z^2))
  let r := (pointPlane y).1
  unfold solidGate
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    ∑ _ : Coord [], u (r-B.r₁) * u (B.r₂-r) * u (Real.sqrt ((y 2)^2)-B.z₁) * u (B.z₂-Real.sqrt ((y 2)^2))) =
      if y ∈ B.solid then 1 else 0
  simp only [scalar_sum, u, Real.sqrt_sq_eq_abs, upper_eq, sub_nonneg]
  have solid : y ∈ B.solid ↔ B.r₁ ≤ r ∧ r ≤ B.r₂ ∧ B.z₁ ≤ |y 2| ∧ |y 2| ≤ B.z₂ := Iff.rfl
  simp only [solid]
  split_ifs <;> simp_all

attribute [local irreducible] prepareCell reflectMix scaleAt

theorem evaluateMode_eval (s : PotentialEntry.PinCellLayout P n) (w : Tensor P)
    (K : Fin n) (B : CellBox) (l : CellMesh.Key) (a b : Fin 3) (σ : ℝ) (y : Space) (o : Coord []) :
    ((evaluateMode s K l a b).eval (boxPoint w B σ y)).get .here o =
      ((PotentialEntry.decodePinCells s w).comp K l a b).eval B ((pointPlane y).1, |y 2|) := by
  by_cases h : l ∈ s.coefficientLabels K
  · simp only [evaluateMode, dite_eq_left h, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    let p := s.polynomial K ⟨l,h⟩ a b
    have habs : (fun _ : Coord [] => ∑ _ : Coord [], Real.sqrt ((y 2)^2)) = fun _ => |y 2| := by
      simp [Real.sqrt_sq_eq_abs]
    change ((CellPolynomials.evaluate p.degree).eval
      ((p.data.eval (.cons w .nil)).append (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂)
      (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) (.cons (fun _ => (pointPlane y).1)
      (.cons (a := R0) (fun _ => ∑ _ : Coord [], Real.sqrt ((y 2)^2)) .nil)))))))).get .here o = _
    rw [tuple_one (p.data.eval (.cons w .nil)), habs, PotentialEntry.pinCells_poly s w K l h a b]
    exact CellPolynomials.evaluate_cellPoly p.degree (PotentialEntry.read p.data w) B
      ((pointPlane y).1, |y 2|) o
  · have hzero : (PotentialEntry.decodePinCells s w).comp K l a b = CellPoly.zero := by
      simp [PotentialEntry.decodePinCells, h]
    rw [hzero]
    simp only [evaluateMode, dite_eq_right h]
    change (0 : ℂ) = CellPoly.zero.eval B _
    simp [CellPoly.zero, CellPoly.eval]

theorem reflectMix_eval (pos neg phase : ℂ) (sign : ℤ) (z : ℝ) (o : Coord []) :
    ((reflectMix sign).eval (.cons (fun _ => pos) (.cons (fun _ => neg) (.cons (fun _ => phase)
      (.cons (fun _ => z) .nil))))).get .here o =
      (phase * (if 0 ≤ z then pos else (sign : ℂ)*neg)).re := by
  unfold reflectMix
  let u : ℝ := 1-(Real.sqrt (z^2)-z)/(2*Real.sqrt (z^2))
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (phase * ((u : ℂ)*pos + (((sign : ℝ)*(1-u) : ℝ) : ℂ)*neg)).re) = _
  simp only [scalar_sum, u, Real.sqrt_sq_eq_abs, upper_eq]
  split_ifs <;> norm_num

end
end AlpogeBuckmaster.Translation.PinCartesian
