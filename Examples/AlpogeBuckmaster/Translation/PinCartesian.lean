import Certificate.PinCartesian
import Translation.PotentialCylEval
import Translation.InstanceDataModelEvalFrame
import Translation.PinCartesianQueries
import Translation.FiniteMatrixMaps

namespace AlpogeBuckmaster.Translation.PinCartesian

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open PotentialEvaluation Classical
open InstanceModel (flat3 rotateMat_eval frameMap_entry)
open private rotateMat addWave from Certificate.InstanceDataModelEval
open private tuple_one scalar_one from Translation.PotentialCylEval
open private coordGate coordGate_eq from Translation.FiniteMatrixMaps
open private scalar_sum from Translation.PotentialCoordinates
open private sum_coord from Translation.DefectFieldsCoordinates
noncomputable section

set_option maxHeartbeats 500000

attribute [local irreducible] prepareCell reflectMix scaleAt

private theorem modeEntry_eval (s : PotentialEntry.PinCellLayout P n) (w : Tensor P)
    (K : Fin n) (box : Fin n → CellBox) (l : CellMesh.Key) (m : ℕ) (a b : Fin 3)
    (σ : ℝ) (y : Space) (o : Coord []) :
    ((modeEntry s K m l a b).eval (boxPoint w (box K) σ y)).get .here o =
      (labelPhase m l σ (pointAngle y) *
        (PotentialEntry.decodePinCells s w).planeValue box K l a b (pointPlane y)).re := by
  let F := PotentialEntry.decodePinCells s w
  let p := ((pointPlane y).1, |y 2|)
  let B := box K
  let env := boxPoint w B σ y
  let sign : ℤ := (if a=0 then 1 else -1)*(if b=0 then 1 else -1)
  let phase := labelPhase m l σ (pointAngle y)
  have pos : ((evaluateMode s K l a b).eval env) = .cons (fun _ => (F.comp K l a b).eval B p) .nil :=
    scalar_one _ _ (evaluateMode_eval s w K B l a b σ y)
  have neg : ((evaluateMode s K (labelFlip l) a b).eval env) =
      .cons (fun _ => (F.comp K (labelFlip l) a b).eval B p) .nil :=
    scalar_one _ _ (evaluateMode_eval s w K B (labelFlip l) a b σ y)
  have ph : (character (2*l.2-l.1) (l.1*m)).eval
      (.cons (fun _ => realCis (pointAngle y)) (.cons (fun _ => σ) .nil)) = .cons (fun _ => phase) .nil :=
    scalar_one _ _ (character_eval (labelTime l) (labelAzimuth m l) σ (pointAngle y))
  simp only [modeEntry, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change ((reflectMix sign).eval ((((evaluateMode s K l a b).eval env).append
    ((evaluateMode s K (labelFlip l) a b).eval env)).append
    (((character (2*l.2-l.1) (l.1*m)).eval (.cons (fun _ => realCis (pointAngle y))
    (.cons (fun _ => σ) .nil))).append (.cons (a := R0) (fun _ => y 2) .nil)))).get .here o = _
  rw [pos, neg, ph]
  simp only [Tuple.append, reflectMix_eval]
  change _ = (phase * (F.planeValue box K l a b (pointPlane y))).re
  have hsign : (sign : ℂ) = ((frameSign a * frameSign b : ℝ) : ℂ) := by
    fin_cases a <;> fin_cases b <;> norm_num [frameSign, sign]
  rw [hsign]
  unfold CellMatField.planeValue labelValueAt
  change _ = (phase * (if 0 ≤ y 2 then (F.comp K l a b).eval B (pointPlane y)
    else ((frameSign a * frameSign b : ℝ) : ℂ) *
      (F.comp K (labelFlip l) a b).eval B ((pointPlane y).1, -(y 2)))).re
  by_cases hy : 0 ≤ y 2
  · simp [hy, p, pointPlane, abs_of_nonneg hy]
  · simp [hy, p, pointPlane, abs_of_neg (lt_of_not_ge hy)]

private theorem scaleAt_eval (n : ℕ) (i j : Fin n) (x : ℝ) :
    ((scaleAt i).eval (.cons (fun _ => x) .nil)).get .here (vecCoord j) =
      if j=i then x else 0 := by
  unfold scaleAt
  change (∑ _ : Coord [], ((if ((j.val : ℤ)-i.val)=0 then 1 else 0 : ℤ) : ℝ)*x) = _
  simp [sub_eq_zero, Fin.ext_iff]

private theorem addWave_eval (v w : Tensor (Vec p)) (i : Fin p) :
    ((addWave p).eval (.cons v (.cons w .nil))).get .here (vecCoord i) =
      v (vecCoord i) + w (vecCoord i) := by
  change (∑ a : Coord [p], ∑ b : Coord [p], (v a+w b)*coordGate i (a 0)*coordGate i (b 0)) = _
  simp_rw [sumVector]
  change (∑ a : Fin p, ∑ b : Fin p,
    (v (vecCoord a)+w (vecCoord b))*coordGate i a*coordGate i b) = _
  simp [coordGate_eq,mul_ite]

private theorem sumVectorMaps_eval (f : α → TensorMap Γ [Vec p]) (is : List α) (env : Tuple Tensor Γ)
    (i : Fin p) : ((sumVectorMaps f is).eval env).get .here (vecCoord i) =
      (is.map fun x => ((f x).eval env).get .here (vecCoord i)).sum := by
  induction is with
  | nil => rfl
  | cons a is ih =>
    rw [sumVectorMaps, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, tuple_one ((f a).eval env),
      tuple_one ((sumVectorMaps f is).eval env)]
    change ((addWave p).eval (.cons _ (.cons _ .nil))).get .here (vecCoord i) = _
    rw [addWave_eval, ih]
    rfl

attribute [local irreducible] modeEntry

private theorem modeVector_eval (s : PotentialEntry.PinCellLayout P n) (w : Tensor P)
    (K : Fin n) (box : Fin n → CellBox) (m : ℕ) (σ : ℝ) (y : Space) (a b : Fin 3) :
    ((modeVector s K m).eval (boxPoint w (box K) σ y)).get .here (vecCoord (flat3 a b)) =
      ∑ l ∈ s.labels K, (labelPhase m l σ (pointAngle y) *
        (PotentialEntry.decodePinCells s w).planeValue box K l a b (pointPlane y)).re := by
  let env := boxPoint w (box K) σ y
  let F := PotentialEntry.decodePinCells s w
  let c := flat3 a b
  let v (l : CellMesh.Key) (i : Fin 9) : ℝ :=
    let ab := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm i
    (labelPhase m l σ (pointAngle y) * F.planeValue box K l ab.1 ab.2 (pointPlane y)).re
  have eval (x : CellMesh.Key × Fin 9) :
      (((modeEntry s K m x.1 ((finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm x.2).1
        ((finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm x.2).2).pipeMaps (scaleAt x.2)).eval env).get
        .here (vecCoord c) = if c=x.2 then v x.1 x.2 else 0 := by
    rw [TensorMap.pipeMaps_eval]
    let ab := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm x.2
    have hv : ((modeEntry s K m x.1 ab.1 ab.2).eval env) =
        .cons (a := R0) (fun _ => v x.1 x.2) .nil :=
      scalar_one _ _ (modeEntry_eval s w K box x.1 m ab.1 ab.2 σ y)
    rw [hv]
    exact scaleAt_eval _ _ _ _
  rw [modeVector, sumVectorMaps_eval, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sumVectorMaps_eval, ← Fin.sum_univ_def]
  trans ∑ j : Fin 9, if c=j then v l j else 0
  · exact Finset.sum_congr rfl fun j _ => eval (l,j)
  · simp [v, c, flat3, F]

private theorem maskMatrix_eval (A : Tensor (Mat 3 3)) (g : ℝ) (i j : Fin 3) :
    (maskMatrix.eval (.cons A (.cons (fun _ => g) .nil))).get .here (pairCoord i j) =
      g*A (pairCoord i j) := by
  change (∑ a : Coord [3,3], ∑ _ : Coord [], g*A a*coordGate i (a 0)*coordGate j (a 1)) = _
  simp only [scalar_sum, sumMatrix]
  change (∑ a : Fin 3, ∑ b : Fin 3, g*A (pairCoord a b)*coordGate i a*coordGate j b) = _
  simp [coordGate_eq,mul_ite]

attribute [local irreducible] modeVector solidGate addMatrices maskMatrix

private theorem cellMatrix_eval (s : PotentialEntry.Layout P n k) (w : Tensor P) (l : Fin k)
    (K : Fin n) (m : ℕ) (σ : ℝ) (y : Space) (i j : Fin 3) :
    ((cellMatrix s l K m).eval (prepared w σ y)).get .here (pairCoord i j) =
      let F := PotentialEntry.decodePinCells (s.pinCells l) w
      let box := (PotentialEntry.decodedMesh s w).box
      (Set.indicator (box K).solid (fun x => ∑ q ∈ F.labels K,
        CellMatField.frameMap (pointAngle x) (fun a b =>
          (labelPhase m q σ (pointAngle x) * F.planeValue box K q a b (pointPlane x)).re))
          y (unitVector j)) i := by
  let F := PotentialEntry.decodePinCells (s.pinCells l) w
  let box := (PotentialEntry.decodedMesh s w).box
  let B := box K
  let env := boxPoint w B σ y
  let v := ((modeVector (s.pinCells l) K m).eval env).get .here
  let phase := fun _ : Coord [] => realCis (pointAngle y)
  let A := (rotateMat.eval (.cons v (.cons phase .nil))).get .here
  let gate := if y ∈ B.solid then (1 : ℝ) else 0
  simp only [cellMatrix, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, prepareCell_eval]
  rw [tuple_one ((modeVector (s.pinCells l) K m).eval env)]
  let boxInput : Tuple Tensor [R0,R0,R0,R0,R0,R0] :=
    .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁)
      (.cons (fun _ => B.z₂) (.cons (fun _ => (pointPlane y).1) (.cons (fun _ => y 2) .nil)))))
  have gateEval : solidGate.eval boxInput = .cons (fun _ => gate) .nil :=
    scalar_one _ _ (solidGate_eval B y)
  change (maskMatrix.eval ((rotateMat.eval (.cons v (.cons phase .nil))).append
    (solidGate.eval boxInput))).get .here (pairCoord i j) = _
  rw [tuple_one (rotateMat.eval _), gateEval]
  simp only [Tuple.append, maskMatrix_eval]
  change gate * A (pairCoord i j) = _
  by_cases hy : y ∈ B.solid
  · rw [Set.indicator_of_mem hy]
    have hgate : gate = 1 := ite_eq_left hy
    rw [hgate, one_mul]
    change (rotateMat.eval (.cons v (.cons phase .nil))).get .here (pairCoord i j) = _
    rw [show phase = fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I) from funext fun _ =>
      (realCis_eq _), rotateMat_eval]
    have vc (a b : Fin 3) : v (vecCoord (flat3 a b)) =
        ∑ q ∈ F.labels K, (labelPhase m q σ (pointAngle y) * F.planeValue box K q a b (pointPlane y)).re :=
      modeVector_eval (s.pinCells l) w K box m σ y a b
    simp only [vc, sum_apply, sum_coord, frameMap_entry, Finset.sum_mul]
    calc
      _ = ∑ a : Fin 3, ∑ q ∈ F.labels K, ∑ b : Fin 3,
        (labelPhase m q σ (pointAngle y) * F.planeValue box K q a b (pointPlane y)).re *
          CertCell.frameUnit (pointAngle y) a i * CertCell.frameUnit (pointAngle y) b j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  · have hgate : gate = 0 := ite_eq_right hy
    rw [Set.indicator_of_notMem hy, hgate, zero_mul]
    rfl

attribute [local irreducible] cellMatrix matrix

/-- The finite Cartesian reconstruction agrees with the exact matrix field
used by the paper, independently of boundary overlaps and reflection. -/
theorem matrix_eval (s : PotentialEntry.Layout P n k) (w : Tensor P) (l : Fin k)
    (m : ℕ) (σ : ℝ) (y : Space) :
    (matrix s l m).eval (sample w σ y) =
      .cons (a := Mat 3 3) (fun u =>
        (PotentialEntry.decodePinShape s w m).pinField l σ y (unitVector (u 1)) (u 0)) .nil := by
  rw [tuple_one ((matrix s l m).eval _)]
  apply congrArg (fun v : Tensor (Mat 3 3) => Tuple.cons v .nil)
  funext u
  rw [← matCoordEta u]
  change ((matrix s l m).eval (sample w σ y)).get .here (pairCoord (u 0) (u 1)) = _
  rw [matrix, TensorMap.pipeMaps_eval, prepare_eval, sumMatrices_eval]
  simp only [← Fin.sum_univ_def, cellMatrix_eval]
  change _ = ((PotentialEntry.decodePinCells (s.pinCells l) w).field
    (PotentialEntry.decodedMesh s w).box m σ y (unitVector (u 1))) (u 0)
  simp only [CellMatField.field, sum_apply, sum_coord]


end
end AlpogeBuckmaster.Translation.PinCartesian
