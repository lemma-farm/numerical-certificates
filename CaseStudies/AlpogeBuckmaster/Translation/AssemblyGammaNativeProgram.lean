import Translation.AssemblyGammaNative
import Translation.AssemblyGammaNativeInputs
import Translation.AssemblyGammaNativeMoments
import Translation.AssemblyGammaNativeTail

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis
open AssemblyElimination Matrix
open private profileCoord from Translation.AssemblyGammaProfiles
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {D : CellLayerData k A e m}
variable {R : CellCalculusEntry D}

private abbrev component : Grad ≃ Fin 9 := finProdFinEquiv
private abbrev weightIndex : Weight k ≃ Fin (k+k) := finSumFinEquiv

private theorem mesh_box_at {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    M.box (K.cast (congrArg CellMesh.count same).symm) = N.box K := by
  subst M
  rfl

/-- Gather the physical actuator and pin coefficients from the same layout
that supplies the paper's pair profile. -/
def pairColumnMap (l : FiniteLayout P s k) (K : Fin n) (ι : l.pairLabels) :
    TensorMap [P] [PolyColumns 9 (k+k) l.pairDegree] :=
  (l.pairCoefficients K).pipeMaps (profileColumns _ _ _ (Fintype.equivFin l.pairLabels ι))

private theorem component_polynomial (A : Profiles D degree) (K : Fin D.mesh.count)
    (ι : A.labels) (c : Fin 9) (j : Fin (k+k)) :
    polynomialColumns
      (((profileColumns _ _ _ (Fintype.equivFin A.labels ι)).eval (.cons (A.coefficients K) .nil)).get .here)
      c j = A.poly K ι.val (weightIndex.symm j) (component.symm c) := by
  rw [profileColumns_eval]
  simp only [polynomialColumns, Profiles.poly, dite_eq_left ι.property, Equiv.apply_symm_apply]
  rfl

private theorem pairColumnMap_polynomial (l : FiniteLayout P s k) (w : Tensor P)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (ι : l.pairLabels)
    (c : Fin 9) (j : Fin (k+k)) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    polynomialColumns (project (pairColumnMap l K' ι) w) c j =
      (l.profiles w D same).poly K ι.val (weightIndex.symm j) (component.symm c) := by
  intro K'
  unfold pairColumnMap project
  rw [TensorMap.pipeMaps_eval, projection_tuple]
  exact component_polynomial (l.profiles w D same) K ι c j

private theorem projection_polynomial (pr : ProjectionViews P R) (w : Tensor P)
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (i : Fin 9) (j : Fin (k+k)) :
    polynomialColumns (project (pr.coefficients K ι) w) i j =
      physical (pr.decode w K ι (weightIndex.symm j) (component.symm i)) := by
  unfold polynomialColumns
  apply congrArg (physical (d := ((R.layouts K).layout ι.val).degCoef))
  funext a b
  change project (pr.coefficients K ι) w (PlaneJoins.coeffCoord i j a b) =
    project (pr.coefficients K ι) w (PlaneJoins.coeffCoord
      (component (component.symm i)) (weightIndex (weightIndex.symm j)) a b)
  simp only [Equiv.apply_symm_apply]

private theorem gram_order (box : CellBox) (W : Poly) (F : Grad → Weight k → Poly) :
    (fun o : Coord [k+k,k+k] => vectorGram box W
      (fun c j => F (component.symm c) (weightIndex.symm j))
      (fun c j => F (component.symm c) (weightIndex.symm j)) (o 0) (o 1)) =
      matrixTable weightIndex (vectorGram box W F F) := by
  funext o
  simp only [matrixTable,vectorGram,Matrix.sum_apply,finiteGram]
  exact component.symm.sum_comp (fun c => finitePair box W (F c (weightIndex.symm (o 1)))
    (F c (weightIndex.symm (o 0))))

private theorem endpoints_at (l : FiniteLayout P s k) (w : Tensor P)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    let box := D.mesh.box K
    (l.toLayout.endpoints K').eval (.cons w .nil) =
      .cons (fun _ => box.r₁) (.cons (fun _ => box.r₂) (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil))) := by
  intro K' box
  let pack (B : CellBox) : Tuple Tensor [R0,R0,R0,R0] :=
    .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil)))
  exact (l.toLayout.endpoints_eq w K').trans (congrArg pack (mesh_box_at same K))

private def selfGram {rows cols d : ℕ} (F : TensorMap [P] [PolyColumns rows cols d])
    (E : TensorMap [P] [R0,R0,R0,R0]) (radial : Bool) : TensorMap [P] [CMat cols cols] :=
  ((F.pairMaps F).pairMaps E).pipeMaps (crossGram rows cols d d radial)

private theorem selfGram_eval {rows cols d : ℕ} (F : TensorMap [P] [PolyColumns rows cols d])
    (E : TensorMap [P] [R0,R0,R0,R0]) (w : Tensor P) (box : CellBox) (valid : IsCellBox box)
    (radial : Bool) (ends : E.eval (.cons w .nil) =
      .cons (fun _ => box.r₁) (.cons (fun _ => box.r₂) (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil)))) :
    let B := polynomialColumns (project F w)
    (selfGram F E radial).eval (.cons w .nil) =
      .cons (fun o => vectorGram box (if radial then MvPolynomial.X 0 else 1) B B (o 0) (o 1)) .nil := by
  intro B
  unfold selfGram
  rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,TensorMap.pairMaps_eval,
    projection_tuple F,ends]
  exact crossGram_eval (project F w) (project F w) box valid radial

private theorem selfGram_reindexed (F : TensorMap [P] [PolyColumns 9 (k+k) d])
    (E : TensorMap [P] [R0,R0,R0,R0]) (w : Tensor P) (box : CellBox) (valid : IsCellBox box)
    (radial : Bool) (ends : E.eval (.cons w .nil) =
      .cons (fun _ => box.r₁) (.cons (fun _ => box.r₂) (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil))))
    (values : Grad → Weight k → Poly) (poly : polynomialColumns (project F w) =
      fun i j => values (component.symm i) (weightIndex.symm j)) :
    let W := if radial then MvPolynomial.X 0 else 1
    (selfGram F E radial).eval (.cons w .nil) = .cons (matrixTable weightIndex (vectorGram box W values values)) .nil := by
  intro W
  exact (selfGram_eval F E w box valid radial ends).trans
    (congrArg (fun t : Tensor (CMat (k+k) (k+k)) => Tuple.cons t .nil)
      ((congrArg (fun f : Fin 9 → Fin (k+k) → Poly =>
        fun o : Coord [k+k,k+k] => vectorGram box W f f (o 0) (o 1)) poly).trans
          (gram_order box W values)))

/-- Cylindrically weighted Gram table for a label outside the resolved set. -/
def gammaOtherMap (l : FiniteLayout P s k) (K : Fin n) (ι : l.pairLabels) :
    TensorMap [P] [CMat (k+k) (k+k)] :=
  selfGram (pairColumnMap l K ι) (l.toLayout.endpoints K) true

set_option maxHeartbeats 600000 in
/-- This table computes the exact matrix used by the unresolved gamma check. -/
theorem gammaOtherMap_eval (l : FiniteLayout P s k) (w : Tensor P)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (ι : l.pairLabels)
    (valid : IsCellBox (D.mesh.box K)) :
    (gammaOtherMap l (K.cast (congrArg CellMesh.count same).symm) ι).eval (.cons w .nil) =
      .cons (matrixTable weightIndex ((l.profiles w D same).gammaOther K ι.val)) .nil := by
  let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
  unfold gammaOtherMap Profiles.gammaOther
  exact selfGram_reindexed (pairColumnMap l K' ι) (l.toLayout.endpoints K') w (D.mesh.box K) valid
    true (endpoints_at l w same K) (fun c g => (l.profiles w D same).poly K ι.val g c)
    (funext fun c => funext fun g => pairColumnMap_polynomial l w same K ι c g)

/-- Physical polynomial residual after removing the packed projection.
Axis cells use the unweighted profile and the cylindrical line moment. -/
def gammaTailMap (l : FiniteLayout P s k) (K' : Fin n) (label : l.pairLabels)
    (pr : ProjectionViews P R) (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (axis : Bool) :
    TensorMap [P] [PolyColumns 9 (k+k) (max (l.pairDegree+1) ((R.layouts K).layout ι.val).degCoef)] :=
  ((pairColumnMap l K' label).pairMaps (pr.coefficients K ι)).pipeMaps (tailColumns 9 (k+k) _ _ (!axis))

theorem gammaTailMap_polynomial (l : FiniteLayout P s k) (w : Tensor P)
    (same : l.toLayout.mesh w = D.mesh) (pr : ProjectionViews P R) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (hi : ι.val ∈ l.pairLabels) (axis : Bool)
    (isAxis : axis = decide ((D.mesh.box K).r₁ = 0)) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    polynomialColumns (project (gammaTailMap l K' ⟨ι.val,hi⟩ pr K ι axis) w) = fun i j =>
      (l.profiles w D same).tail (pr.decode w) K ι (weightIndex.symm j) (component.symm i) := by
  intro K'
  funext i j
  unfold gammaTailMap project
  rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,
    projection_tuple (pairColumnMap l K' ⟨ι.val,hi⟩),projection_tuple (pr.coefficients K ι)]
  let F := project (pairColumnMap l K' ⟨ι.val,hi⟩) w
  let G := project (pr.coefficients K ι) w
  change polynomialColumns (((tailColumns 9 (k+k) _ _ (!axis)).eval (.cons F (.cons G .nil))).get .here) i j = _
  have side : (!axis) = decide ((D.mesh.box K).r₁ ≠ 0) := by
    rw [isAxis]
    by_cases h : (D.mesh.box K).r₁ = 0 <;> simp [h]
  rw [side]
  exact tailColumns_profiles _ _ K ι _ _ F G i j
    (pairColumnMap_polynomial l w same K ⟨ι.val,hi⟩ i j) (projection_polynomial pr w K ι i j)

/-- Gram of the projected residual from the same profile and coefficients. -/
def gammaResolvedMap (l : FiniteLayout P s k) (K' : Fin n) (label : l.pairLabels)
    (pr : ProjectionViews P R) (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (axis : Bool) :
    TensorMap [P] [CMat (k+k) (k+k)] :=
  selfGram (gammaTailMap l K' label pr K ι axis) (l.toLayout.endpoints K') axis

set_option maxHeartbeats 600000 in
/-- The resolved Gram check uses the same finite projection as the normal
moment equations. -/
theorem gammaResolvedMap_eval (l : FiniteLayout P s k) (w : Tensor P)
    (same : l.toLayout.mesh w = D.mesh) (pr : ProjectionViews P R) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (hi : ι.val ∈ l.pairLabels) (axis : Bool)
    (isAxis : axis = decide ((D.mesh.box K).r₁ = 0)) (valid : IsCellBox (D.mesh.box K)) :
    (gammaResolvedMap l (K.cast (congrArg CellMesh.count same).symm) ⟨ι.val,hi⟩ pr K ι axis).eval
      (.cons w .nil) = .cons (matrixTable weightIndex ((l.profiles w D same).gammaResolved (pr.decode w) K ι)) .nil := by
  let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
  let F := gammaTailMap l K' ⟨ι.val,hi⟩ pr K ι axis
  let E := l.toLayout.endpoints K'
  let V (c : Grad) (g : Weight k) := (l.profiles w D same).tail (pr.decode w) K ι g c
  have evaluated := selfGram_reindexed F E w (D.mesh.box K) valid axis (endpoints_at l w same K) V
    (gammaTailMap_polynomial l w same pr K ι hi axis isAxis)
  have weight : (if axis then MvPolynomial.X 0 else 1 : Poly) = lineWeight (D.mesh.box K) := by
    rw [isAxis]
    by_cases h : (D.mesh.box K).r₁ = 0 <;> simp [lineWeight,h]
  unfold gammaResolvedMap Profiles.gammaResolved
  exact evaluated.trans (congrArg
    (fun W : Poly => Tuple.cons (matrixTable weightIndex (vectorGram (D.mesh.box K) W V V)) .nil) weight)

/-- Residual normal moments for every kept physical monomial. -/
def gammaNormalMap (l : FiniteLayout P s k) (K' : Fin n) (label : l.pairLabels)
    (pr : ProjectionViews P R) (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (axis : Bool) :
    TensorMap [P] [ProjectionCoefficients k ((R.layouts K).layout ι.val).degCoef] :=
  let F := gammaTailMap l K' label pr K ι axis
  (F.pairMaps (l.toLayout.endpoints K')).pipeMaps (normalMoments 9 (k+k) _ _ axis)

theorem gammaNormalMap_eval (l : FiniteLayout P s k) (w : Tensor P)
    (same : l.toLayout.mesh w = D.mesh) (pr : ProjectionViews P R) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (hi : ι.val ∈ l.pairLabels) (axis : Bool)
    (isAxis : axis = decide ((D.mesh.box K).r₁ = 0)) (valid : IsCellBox (D.mesh.box K)) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    let e := ((R.layouts K).layout ι.val).degCoef
    (gammaNormalMap l K' ⟨ι.val,hi⟩ pr K ι axis).eval (.cons w .nil) =
      .cons (fun o : Coord [9,k+k,e+1,e+1] => finitePair (D.mesh.box K) (lineWeight (D.mesh.box K))
        ((l.profiles w D same).tail (pr.decode w) K ι (weightIndex.symm (o 1)) (component.symm (o 0)))
        (monomial (o 2).val (o 3).val)) .nil := by
  intro K' e
  let F := project (gammaTailMap l K' ⟨ι.val,hi⟩ pr K ι axis) w
  unfold gammaNormalMap
  rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,
    projection_tuple (gammaTailMap l K' ⟨ι.val,hi⟩ pr K ι axis),endpoints_at l w same K]
  change (normalMoments 9 (k+k) _ e axis).eval (normalMomentInputs F (D.mesh.box K)) = _
  rw [normalMoments_eval F _ valid axis e,
    gammaTailMap_polynomial l w same pr K ι hi axis isAxis]
  have weight : (if axis then MvPolynomial.X 0 else 1 : Poly) = lineWeight (D.mesh.box K) := by
    rw [isAxis]
    by_cases h : (D.mesh.box K).r₁ = 0 <;> simp [lineWeight,h]
  rw [weight]

/-- Vanishing of the finite moment residuals proves the projection field of
`AssemblyGamma.Checks` on the actual packed profiles. -/
theorem normalEquations_of_native_checks (l : FiniteLayout P s k) (w : Tensor P)
    (same : l.toLayout.mesh w = D.mesh) (pr : ProjectionViews P R) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (hi : ι.val ∈ l.pairLabels) (axis : Bool)
    (isAxis : axis = decide ((D.mesh.box K).r₁ = 0)) (valid : IsCellBox (D.mesh.box K))
    (check : ∀ (g : Weight k) (c : Grad),
      let map := gammaNormalMap l (K.cast (congrArg CellMesh.count same).symm) ⟨ι.val,hi⟩ pr K ι axis
      let e := ((R.layouts K).layout ι.val).degCoef
      TreeGauge.EntriesVanish (fun o : Coord [e+1,e+1] =>
        (project map w) (PlaneJoins.coeffCoord (component c) (weightIndex g) (o 0) (o 1)))) :
    (l.profiles w D same).NormalEquations (pr.decode w) K ι := by
  intro g c i j
  have h := (check g c).at i j
  unfold project at h
  erw [gammaNormalMap_eval l w same pr K ι hi axis isAxis valid] at h
  change finitePair (D.mesh.box K) (lineWeight (D.mesh.box K))
    ((l.profiles w D same).tail (pr.decode w) K ι
      (weightIndex.symm (weightIndex g)) (component.symm (component c))) (monomial i.val j.val) = 0 at h
  simpa only [Equiv.symm_apply_apply] using h

end
end AlpogeBuckmaster.Translation.AssemblyGamma
