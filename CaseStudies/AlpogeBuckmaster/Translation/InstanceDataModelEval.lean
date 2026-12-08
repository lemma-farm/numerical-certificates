import Translation.InstanceDataModelEvalWaves
import Translation.InstanceDataModelEvalFrame
import Auxiliary.ShiftPoints

namespace AlpogeBuckmaster.Translation.InstanceModel
open NumericalCertificates RealNode CellPolynomials Breakdown Breakdown.CertCell
open Breakdown.CertCell.CellCalculus (ownSolid)
open Breakdown.CellCert.CellAnalysis (CellBox)
open private rotateVec rotateMat modeComponent frameArg from Certificate.InstanceDataModelEval
open private vecField matField from Translation.InstanceDataModel
open private one from Translation.AppendBlock
open private sum_coord from Translation.DefectFieldsCoordinates
noncomputable section

/-- The Cartesian components of the two vector fields followed by the
Cartesian entries of strain and vorticity gradient. -/
def modelTensor (P : ModelPolys n) (box : Fin n → CellBox) (m : ℕ) (σ : ℝ) (y : Space) :
    Tuple Tensor [Vec 3,Vec 3,Mat 3 3,Mat 3 3] :=
  .cons (fun u => P.velocity.field box m σ y (u 0))
    (.cons (fun u => P.vorticity.field box m σ y (u 0))
      (.cons (fun u => P.strain.field box m σ y (unitVector (u 1)) (u 0))
        (.cons (fun u => P.vorticityGrad.field box m σ y (unitVector (u 1)) (u 0)) .nil)))

private def physicalArgs (s : Layout n) (w : Tensor (Data s)) (B : CellBox) (σ : ℝ) (y : Space) :
    Tuple Tensor (EvalPrepared s) :=
  evalArgs s w B (pointPlane y).1 |y 2| (if 0 ≤ y 2 then 1 else 0)
    (Complex.exp ((pointAngle y : ℂ)*Complex.I)) σ

private theorem waveTrace (s : Layout n) (w : Tensor (Data s)) (box : Fin n → CellBox) (K : Fin n)
    (f : Field) (m : ℕ) (σ : ℝ) (y : Space) (ι : Label) (a : ℕ) (sign : ℝ)
    (hs : modeSign f a = sign) :
    waveAt s w K f m (box K) (pointPlane y).1 |y 2| (if 0 ≤ y 2 then 1 else 0) σ (pointAngle y) ι a =
      (labelPhase m ι σ (pointAngle y) *
        labelValueAt box (fun L j => polynomial s w L f j a) K ι sign (pointPlane y)).re := by
  by_cases h : 0 ≤ y 2
  · simp [waveAt, labelValueAt, pointPlane, h, abs_of_nonneg h]
  · simp [waveAt,labelValueAt,pointPlane,h,abs_of_nonpos (le_of_not_ge h),hs,reflectLabel,labelFlip,Complex.real_smul]

private def vecModes (F : CellVecField n) (box : Fin n → CellBox) (K : Fin n) (m : ℕ) (σ : ℝ)
    (y : Space) : Tensor (Vec 3) :=
  fun u => ∑ ι ∈ F.labels K, (labelPhase m ι σ (pointAngle y) * F.planeValue box K ι (u 0) (pointPlane y)).re

private def matModes (F : CellMatField n) (box : Fin n → CellBox) (K : Fin n) (m : ℕ) (σ : ℝ)
    (y : Space) : Tensor (Vec 9) :=
  fun u =>
    let ij := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm (u 0)
    ∑ ι ∈ F.labels K, (labelPhase m ι σ (pointAngle y) *
      F.planeValue box K ι ij.1 ij.2 (pointPlane y)).re

private theorem frameArg_eval (s : Layout n) (w : Tensor (Data s)) (B : CellBox) (σ : ℝ) (y : Space) :
    (frameArg s).eval (physicalArgs s w B σ y) =
      .cons (fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I)) .nil := rfl

private theorem modeVec_eval (s : Layout n) (w : Tensor (Data s)) (box : Fin n → CellBox) (K : Fin n)
    (m : ℕ) (σ : ℝ) (y : Space) (f : Field) (index : Fin f.components → Fin 3)
    (hi : ∀ a, (index a).val = a.val) (hs : ∀ a, modeSign f a.val = frameSign (index a)) :
    ((modeComponent s K f m).eval (physicalArgs s w (box K) σ y)) =
      .cons (F := Tensor) (a := Vec f.components)
        (fun u => vecModes (vecField s w f) box K m σ y (vecCoord (index (u 0))))
        (.cons (fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I)) .nil) := by
  let out := (sumWaves s K f m (evaluationLabels s K f)).eval (physicalArgs s w (box K) σ y)
  have hout : out.get .here = fun u =>
      vecModes (vecField s w f) box K m σ y (vecCoord (index (u 0))) := by
    funext u
    let a : Fin f.components := u 0
    have hu : u = vecCoord a := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [hu]
    change out.get .here (vecCoord a) = vecModes (vecField s w f) box K m σ y (vecCoord (index a))
    rw [show out.get .here (vecCoord a) = _ from
      fieldWaves_eval s K f m w (box K) (pointPlane y).1 |y 2| (if 0 ≤ y 2 then 1 else 0) σ (pointAngle y) a]
    simp only [vecModes,vecField]
    apply Finset.sum_congr rfl
    intro ι _
    have h := waveTrace s w box K f m σ y ι a.val _ (hs a)
    change _ = (labelPhase m ι σ (pointAngle y) * labelValueAt box
      (fun L j => polynomial s w L f j (index a).val) K ι (frameSign (index a)) (pointPlane y)).re
    rw [hi]
    exact h
  rw [modeComponent,TensorMap.pairMaps_eval,frameArg_eval]
  change out.append _ = _
  rw [one out,hout]
  rfl

private theorem modeMat_eval (s : Layout n) (w : Tensor (Data s)) (box : Fin n → CellBox) (K : Fin n)
    (m : ℕ) (σ : ℝ) (y : Space) (f : Field) (index : Fin f.components → Fin 9)
    (hi : ∀ j, (index j).val = j.val)
    (hs : ∀ a b : Fin 3, modeSign f (3*a.val+b.val : ℕ) = frameSign a*frameSign b) :
    ((modeComponent s K f m).eval (physicalArgs s w (box K) σ y)) =
      .cons (F := Tensor) (a := Vec f.components)
        (fun u => matModes (matField s w f) box K m σ y (vecCoord (index (u 0))))
        (.cons (fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I)) .nil) := by
  let out := (sumWaves s K f m (evaluationLabels s K f)).eval (physicalArgs s w (box K) σ y)
  have hout : out.get .here = fun u =>
      matModes (matField s w f) box K m σ y (vecCoord (index (u 0))) := by
    funext u
    let j : Fin f.components := u 0
    have hu : u = vecCoord j := by funext i; exact Fin.cases rfl (fun a => Fin.elim0 a) i
    rw [hu]
    change out.get .here (vecCoord j) = matModes (matField s w f) box K m σ y (vecCoord (index j))
    rw [show out.get .here (vecCoord j) = _ from
      fieldWaves_eval s K f m w (box K) (pointPlane y).1 |y 2| (if 0 ≤ y 2 then 1 else 0) σ (pointAngle y) j]
    let ab := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm (index j)
    have hflat : flat3 ab.1 ab.2 = index j := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).apply_symm_apply (index j)
    have hj : 3*ab.1.val+ab.2.val = j.val :=
      (flat3_val ab.1 ab.2).symm.trans ((congrArg Fin.val hflat).trans (hi j))
    have sign : modeSign f j.val = frameSign ab.1*frameSign ab.2 := hj ▸ hs ab.1 ab.2
    simp only [matModes,matField]
    apply Finset.sum_congr rfl
    intro ι _
    have h := waveTrace s w box K f m σ y ι j.val _ sign
    change _ = (labelPhase m ι σ (pointAngle y) * labelValueAt box
      (fun L q => polynomial s w L f q (3*ab.1.val+ab.2.val)) K ι (frameSign ab.1*frameSign ab.2)
      (pointPlane y)).re
    rw [hj]
    exact h
  rw [modeComponent,TensorMap.pairMaps_eval,frameArg_eval]
  change out.append _ = _
  rw [one out,hout]
  rfl

private theorem rotateVec_paper (F : CellVecField n) (box : Fin n → CellBox) (K : Fin n) (m : ℕ) (σ : ℝ)
    (y : Space) (inside : y ∈ (box K).solid) (outside : ∀ L, L ≠ K → y ∉ (box L).solid) :
    rotateVec.eval (.cons (vecModes F box K m σ y)
      (.cons (fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I)) .nil)) =
    .cons (a := Vec 3) (fun u => F.field box m σ y (u 0)) .nil := by
  let out := rotateVec.eval (.cons (vecModes F box K m σ y)
    (.cons (fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I)) .nil))
  refine (one out).trans (congrArg (fun x : Tensor (Vec 3) => Tuple.cons x .nil) ?_)
  funext u
  let i : Fin 3 := u 0
  have hu : u = vecCoord i := by funext a; exact Fin.cases rfl (fun b => Fin.elim0 b) a
  rw [hu]
  change out.get .here (vecCoord i) = F.field box m σ y i
  rw [show out.get .here (vecCoord i) = _ from rotateVec_eval _ _ i]
  unfold CellVecField.field
  rw [Finset.sum_eq_single K, Set.indicator_of_mem inside]
  · simp only [vecModes, sum_coord, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  · intro L _ ne
    exact Set.indicator_of_notMem (outside L ne) _
  · simp

private theorem rotateMat_paper (F : CellMatField n) (box : Fin n → CellBox) (K : Fin n) (m : ℕ) (σ : ℝ)
    (y : Space) (inside : y ∈ (box K).solid) (outside : ∀ L, L ≠ K → y ∉ (box L).solid) :
    rotateMat.eval (.cons (matModes F box K m σ y)
      (.cons (fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I)) .nil)) =
    .cons (a := Mat 3 3) (fun u => F.field box m σ y (unitVector (u 1)) (u 0)) .nil := by
  let out := rotateMat.eval (.cons (matModes F box K m σ y)
    (.cons (fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I)) .nil))
  refine (one out).trans (congrArg (fun x : Tensor (Mat 3 3) => Tuple.cons x .nil) ?_)
  funext u
  let i : Fin 3 := u 0
  let j : Fin 3 := u 1
  have hu : u = pairCoord i j := by
    funext a
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun b => Fin.elim0 b) k) a
  rw [hu]
  change out.get .here (pairCoord i j) = F.field box m σ y (unitVector j) i
  rw [show out.get .here (pairCoord i j) = _ from rotateMat_eval _ _ i j]
  unfold CellMatField.field
  rw [Finset.sum_eq_single K, Set.indicator_of_mem inside]
  · simp only [matModes,vecCoord,Fin.cases_zero,flat3,Equiv.symm_apply_apply,sum_apply,
      sum_coord,frameMap_entry,Finset.sum_mul]
    let term (a b : Fin 3) (ι : Label) :=
      (labelPhase m ι σ (pointAngle y) * F.planeValue box K ι a b (pointPlane y)).re *
        frameUnit (pointAngle y) a i * frameUnit (pointAngle y) b j
    change (∑ a, ∑ b, ∑ ι ∈ F.labels K, term a b ι) = ∑ ι ∈ F.labels K, ∑ a, ∑ b, term a b ι
    calc
      _ = ∑ a, ∑ ι ∈ F.labels K, ∑ b, term a b ι :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  · intro L _ ne
    exact Set.indicator_of_notMem (outside L ne) _
  · simp

set_option maxHeartbeats 750000 in
/-- When the point belongs to just one solid, its finite cell evaluation
agrees with the four paper fields. This includes uniquely owned axis points. -/
theorem cellEvaluate_unique (s : Layout n) (K : Fin n) (m : ℕ)
    (w : Tensor (Data s)) (walls : Tensor (CellMesh.Data n)) (σ : ℝ) (y : Space)
    (inside : y ∈ (CellMesh.decodeBox walls K).solid)
    (outside : ∀ L, L ≠ K → y ∉ (CellMesh.decodeBox walls L).solid) :
    (cellEvaluate s K m).eval
      (.cons w (.cons walls (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))) =
      modelTensor (model s w) (CellMesh.decodeBox walls) m σ y := by
  let box := CellMesh.decodeBox walls
  let v := physicalArgs s w (box K) σ y
  have hp : (prepareEval s K).eval
      (.cons w (.cons walls (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))) = v :=
    prepareEval_eval s K w walls σ y
  have evalVec {F : CellVecField n} {g : TensorMap (EvalPrepared s) [Vec 3,C0]}
      (hg : g.eval v = .cons (F := Tensor) (a := Vec 3)
        (fun u => vecModes F box K m σ y (vecCoord (u 0)))
        (.cons (fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I)) .nil)) :
      (g.pipeMaps rotateVec).eval v =
        .cons (a := Vec 3) (fun u => F.field box m σ y (u 0)) .nil := by
    have eta : (fun u : Coord [3] => vecModes F box K m σ y (vecCoord (u 0))) = vecModes F box K m σ y := by
      funext u
      congr 1
      funext j
      exact Fin.cases rfl (fun k => Fin.elim0 k) j
    have data := hg.trans (congrArg (fun t : Tensor (Vec 3) => Tuple.cons t
      (.cons (a := C0) (fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I)) .nil)) eta)
    exact (TensorMap.pipeMaps_eval g rotateVec v).trans ((congrArg rotateVec.eval data).trans
      (rotateVec_paper F box K m σ y inside outside))
  have evalMat {F : CellMatField n} {g : TensorMap (EvalPrepared s) [Vec 9,C0]}
      (hg : g.eval v = .cons (F := Tensor) (a := Vec 9)
        (fun u => matModes F box K m σ y (vecCoord (u 0)))
        (.cons (fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I)) .nil)) :
      (g.pipeMaps rotateMat).eval v =
        .cons (a := Mat 3 3) (fun u => F.field box m σ y (unitVector (u 1)) (u 0)) .nil := by
    have eta : (fun u : Coord [9] => matModes F box K m σ y (vecCoord (u 0))) = matModes F box K m σ y := by
      funext u
      congr 1
      funext j
      exact Fin.cases rfl (fun k => Fin.elim0 k) j
    have data := hg.trans (congrArg (fun t : Tensor (Vec 9) => Tuple.cons t
      (.cons (a := C0) (fun _ => Complex.exp ((pointAngle y : ℂ)*Complex.I)) .nil)) eta)
    exact (TensorMap.pipeMaps_eval g rotateMat v).trans ((congrArg rotateMat.eval data).trans
      (rotateMat_paper F box K m σ y inside outside))
  have eV := evalVec (modeVec_eval s w box K m σ y .velocity id (fun _ => rfl) (fun a => (vector_sign a).1))
  have eW := evalVec (modeVec_eval s w box K m σ y .vorticity id (fun _ => rfl) (fun a => (vector_sign a).2))
  have eS := evalMat (modeMat_eval s w box K m σ y .strain id (fun _ => rfl) (fun a b => (matrix_sign a b).1))
  have eG := evalMat (modeMat_eval s w box K m σ y .vorticityGrad id (fun _ => rfl) (fun a b => (matrix_sign a b).2))
  let V := (modeComponent s K .velocity m).pipeMaps rotateVec
  let W := (modeComponent s K .vorticity m).pipeMaps rotateVec
  let S := (modeComponent s K .strain m).pipeMaps rotateMat
  let G := (modeComponent s K .vorticityGrad m).pipeMaps rotateMat
  let combined := (V.pairMaps W).pairMaps (S.pairMaps G)
  have vecs := (TensorMap.pairMaps_eval V W v).trans (congrArg₂ Tuple.append eV eW)
  have mats := (TensorMap.pairMaps_eval S G v).trans (congrArg₂ Tuple.append eS eG)
  exact (TensorMap.pipeMaps_eval (prepareEval s K) combined _).trans
    ((congrArg combined.eval hp).trans
      ((TensorMap.pairMaps_eval (V.pairMaps W) (S.pairMaps G) v).trans (congrArg₂ Tuple.append vecs mats)))

/-- The paper's own-solid condition supplies unique ownership. -/
theorem cellEvaluate_ownSolid (s : Layout n) (K : Fin n) (m : ℕ)
    (w : Tensor (Data s)) (walls : Tensor (CellMesh.Data n)) (σ : ℝ) (y : Space)
    (h : y ∈ ownSolid (CellMesh.decodeBox walls) K) :
    (cellEvaluate s K m).eval
      (.cons w (.cons walls (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))) =
      modelTensor (model s w) (CellMesh.decodeBox walls) m σ y :=
  cellEvaluate_unique s K m w walls σ y h.1 h.2.2

/-- The finite evaluation also applies directly to an installed model on the
shared mesh. The cell index is transported by the mesh count equality. -/
theorem installedCellEvaluate_ownSolid (s : Layout n) (K : Fin n) (w : Tensor (Data s))
    (walls : Tensor (CellMesh.Data n)) (D : CellLayerData k C nE nM) (count : D.mesh.count=n)
    (hmodel : withModel s w D count = D)
    (hbox : ∀ L : Fin D.mesh.count, D.mesh.box L = CellMesh.decodeBox walls (L.cast count))
    (σ : ℝ) (y : Space) (h : y ∈ ownSolid D.mesh.box (K.cast count.symm)) :
    (cellEvaluate s K D.azimuthOrder).eval
      (.cons w (.cons walls (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))) =
      modelTensor D.model D.mesh.box D.azimuthOrder σ y := by
  subst n
  have box : D.mesh.box = CellMesh.decodeBox walls := funext hbox
  have same := congrArg (fun d : CellLayerData k C nE nM =>
    (⟨d.mesh.count,d.model⟩ : Sigma ModelPolys)) hmodel
  have models : model s w = D.model := eq_of_heq (Sigma.mk.inj same).2
  rw [box] at h ⊢
  rw [← models]
  exact cellEvaluate_ownSolid s K D.azimuthOrder w walls σ y h

end
end AlpogeBuckmaster.Translation.InstanceModel
