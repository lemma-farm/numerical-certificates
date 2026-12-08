import Translation.MemberPhaseHessProgram
import Translation.ProfileChart
import Translation.MovedSlopeJet
import Translation.MovedRadialSmooth
import Translation.VelocityPhaseHess

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode ShiftEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio)
open private phasePreparedBase phasePreparedGeometry phaseGeometryValues phaseGeometryData
  phaseGeometryLength phasePreparedInputs phasePreparedJet prepareDirections
  from Translation.MemberPhaseHessProgram
noncomputable section

attribute [local irreducible] prepare movedSlopeJet phaseHessProgram

private theorem preparedPhaseInputs_eval (s : Layout) (phase : TensorMap (Prepared s) [C0,R0])
    (slopes : TensorMap (Prepared s) [R0,R0,R0]) (env : Tuple Tensor (PreparedDirections s))
    (p : Tuple Tensor (Prepared s)) (d st : ℝ) (z : ℂ)
    (s₀ s₂ : Tensor R0) (y v w : Tensor (Vec 3)) (r L : Tensor R0)
    (base : (phasePreparedBase s).eval env = p)
    (hphase : phase.eval p = .cons (fun _ => z) (.cons (fun _ => d) .nil))
    (hslope : slopes.eval p = .cons s₀ (.cons (fun _ => st) (.cons s₂ .nil)))
    (coords : (phasePreparedGeometry s).eval env =
      .cons y (.cons v (.cons w (.cons r (.cons L .nil))))) :
    (phasePreparedInputs s phase slopes).eval env =
      .cons (fun _ => z) (.cons (fun _ => d) (.cons (fun _ => st)
        (.cons y (.cons v (.cons w (.cons r (.cons L .nil))))))) := by
  unfold phasePreparedInputs
  simp only [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,base,hphase,hslope,coords]
  rfl

private theorem preparedBase_eval (s : Layout) (point : Tuple Tensor (Prepared s))
    (dirs : Tuple Tensor [Vec 3,Vec 3]) :
    (phasePreparedBase s).eval (point.append dirs) = point := by
  cases point with | cons w point =>
  cases point with | cons t point =>
  cases point with | cons x point =>
  cases point with | cons y point =>
  cases point with | cons r point =>
  cases point with | cons sq point =>
  cases point with | cons q point =>
  cases point with | cons σ point =>
  cases point
  rfl

private theorem preparedGeometry_eval (s : Layout) (b : Tensor (Data s))
    (t x r sq σ : Tensor R0) (q : Tensor (Vec s.parameters)) (y v w : Tensor (Vec 3))
    (L : ℝ) (hL : vectorEntry b 0 = L) :
    let point : Tuple Tensor (Prepared s) := .cons b (.cons t (.cons x
      (.cons y (.cons r (.cons sq (.cons q (.cons σ .nil)))))))
    let dirs : Tuple Tensor [Vec 3,Vec 3] := .cons v (.cons w .nil)
    (phasePreparedGeometry s).eval (point.append dirs) =
      .cons y (.cons v (.cons w (.cons r (.cons (fun _ => L) .nil)))) := by
  intro point dirs
  let read : Tensor R0 := (readAt (.here : Slot [Data s] _) 0).eval (.cons b .nil)
  have readEq (o : Coord []) : read o = L :=
    (readAt_eval (.here : Slot [Data s] _) 0 (.cons b .nil) o).trans hL
  have vecs : (phaseGeometryValues s).eval (point.append dirs) =
      .cons y (.cons v (.cons w (.cons r .nil))) := rfl
  have hdr : (phaseGeometryData s).eval (point.append dirs) = .cons b .nil := rfl
  have len : (phaseGeometryLength s).eval (.cons b .nil) = .cons read .nil := rfl
  rw [phasePreparedGeometry,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval,vecs,hdr,len,
    funext readEq]
  rfl

private theorem phasePackedJet_eval (s : Layout) (m : ℤ)
    (phaseMap : TensorMap (Prepared s) [C0,R0])
    (slopeMap : TensorMap (Prepared s) [R0,R0,R0]) (b : Tensor (Data s))
    (q : Tensor (Vec s.parameters)) (σ : ℝ) (P : ShapeParams) (y v w : Space)
    (d : ℝ) (jet : Fin 3 → ℝ) (z : ℂ)
    (hL : vectorEntry b 0 = P.chartLength) :
    let point : Tuple Tensor (Prepared s) := .cons b (.cons (fun _ => chartCoord P y)
      (.cons (fun _ => heightRatio y) (.cons (vectorTensor y) (.cons (fun _ => ‖y‖)
        (.cons (fun _ => ‖y‖^2) (.cons q (.cons (fun _ => σ) .nil)))))))
    let env : Tuple Tensor (HessQuery s) := .cons b (.cons q (.cons (fun _ => σ)
      (.cons (vectorTensor y) (.cons (vectorTensor v) (.cons (vectorTensor w) .nil)))))
    phaseMap.eval point = .cons (fun _ => z) (.cons (fun _ => d) .nil) →
    slopeMap.eval point = .cons (fun _ => jet 0) (.cons (fun _ => jet 1)
      (.cons (fun _ => jet 2) .nil)) →
    ((prepareDirections s).pipeMaps (phasePreparedJet s m phaseMap slopeMap)).eval env =
      (phaseHessProgram m).eval
        (.cons (fun _ => z) (.cons (fun _ => d) (.cons (fun _ => jet 1)
          (.cons (vectorTensor y) (.cons (vectorTensor v) (.cons (vectorTensor w)
            (.cons (fun _ => ‖y‖) (.cons (fun _ => P.chartLength) .nil)))))))) := by
  intro point env phase slopes
  let raw : Tuple Tensor [Data s,Vec s.parameters,R0,Vec 3] :=
    .cons b (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))
  let dirs : Tuple Tensor [Vec 3,Vec 3] := .cons (vectorTensor v) (.cons (vectorTensor w) .nil)
  have prep : (prepareDirections s).eval env = Tuple.append point dirs := by
    unfold prepareDirections
    rw [TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
    change Tuple.append ((prepare s).eval raw) dirs = _
    rw [show (prepare s).eval raw = point from prepare_space s b q (fun _ => σ) y _ hL]
  have coords := preparedGeometry_eval s b (fun _ => chartCoord P y) (fun _ => heightRatio y)
    (fun _ => ‖y‖) (fun _ => ‖y‖^2) (fun _ => σ) q
    (vectorTensor y) (vectorTensor v) (vectorTensor w) P.chartLength hL
  have base := preparedBase_eval s point dirs
  have inputs := preparedPhaseInputs_eval s phaseMap slopeMap
    (point.append dirs) point d (jet 1) z (fun _ => jet 0) (fun _ => jet 2)
    (vectorTensor y) (vectorTensor v) (vectorTensor w) (fun _ => ‖y‖) (fun _ => P.chartLength)
    base phase slopes coords
  rw [TensorMap.pipeMaps_eval,prep,phasePreparedJet,TensorMap.pipeMaps_eval,inputs]

theorem phasePackedHess_eval (s : Layout) (k : Key) (b : Tensor (Data s))
    (q : Tensor (Vec s.parameters)) (σ : ℝ) (P : ShapeParams) (y v w : Space)
    (d : ℝ) (jet : Fin 3 → ℝ) (z : ℂ)
    (hL : vectorEntry b 0 = P.chartLength) :
    let point : Tuple Tensor (Prepared s) := .cons b (.cons (fun _ => chartCoord P y)
      (.cons (fun _ => heightRatio y) (.cons (vectorTensor y) (.cons (fun _ => ‖y‖)
        (.cons (fun _ => ‖y‖^2) (.cons q (.cons (fun _ => σ) .nil)))))))
    let env : Tuple Tensor (HessQuery s) := .cons b (.cons q (.cons (fun _ => σ)
      (.cons (vectorTensor y) (.cons (vectorTensor v) (.cons (vectorTensor w) .nil)))))
    (movedPhase s k).eval point = .cons (fun _ => z) (.cons (fun _ => d) .nil) →
    (movedSlopeJet s k).eval point = .cons (fun _ => jet 0) (.cons (fun _ => jet 1)
      (.cons (fun _ => jet 2) .nil)) →
    (phasePackedHess s k).eval env =
      (phaseHessProgram (k.azimuth * (azimuthOrder : ℤ))).eval
        (.cons (fun _ => z) (.cons (fun _ => d) (.cons (fun _ => jet 1)
          (.cons (vectorTensor y) (.cons (vectorTensor v) (.cons (vectorTensor w)
            (.cons (fun _ => ‖y‖) (.cons (fun _ => P.chartLength) .nil)))))))) :=
  phasePackedJet_eval s _ (movedPhase s k) (movedSlopeJet s k) b q σ P y v w d jet z hL

end
end AlpogeBuckmaster.Translation.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ShiftEnclosure ProfileKey
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio)
open private space_ne_zero from Translation.PressureEvaluation
open private movedPhase_prepared from Translation.MovedKeyPhase
open private axisHessPrefix from Translation.MemberPhaseHessProgram
noncomputable section

/-- The decoded phase is twice continuously differentiable at every
point away from the rotation axis. -/
theorem movedKeyPhase_contDiffAt (c : Chart) (rs : List Member) (data : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (κ : FieldKey) (σ : ℝ) (y : Space)
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    ContDiffAt ℝ 2 (keyPhase (movedShapeParams c rs data.val q) κ σ) y := by
  have hs : 0 < ‖y‖^2 := pow_pos (norm_pos_iff.mpr (space_ne_zero offAxis)) 2
  exact keyPhase_contDiffAt _ _ _ _ (movedRadialPhase_contDiffAt c rs data q hs) offAxis

private theorem member_phase_packed (c : Chart) (rs : List Member) (g : MeshLayout) (k : Key)
    (data : (certificate c rs).witness) (b : Tensor (ProfileKey.Data (layout c g)))
    (head : ∀ i < header c, packedEntry b 0 i = packedEntry data.val 0 i)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y v w : Space) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0)
    (hread : vectorEntry b 0 = (shapeParams c rs data.val).chartLength) :
    let P := movedShapeParams c rs data.val q
    let κ : FieldKey := ⟨(k.azimuth,k.timeLabel),k.phaseIndex⟩
    let env : Tuple Tensor (HessQuery (layout c g)) := .cons b (.cons q (.cons (fun _ => σ)
      (.cons (vectorTensor y) (.cons (vectorTensor v) (.cons (vectorTensor w) .nil)))))
    (phasePackedHess (layout c g) k).eval env =
      .cons (fun _ => keyPhase P κ σ y) (.cons (fun _ => fderiv ℝ (keyPhase P κ σ) y v)
        (.cons (fun _ => fderiv ℝ (keyPhase P κ σ) y w)
          (.cons (fun _ => fderiv ℝ (fun p => fderiv ℝ (keyPhase P κ σ) p w) y v) .nil))) := by
  intro P κ env
  have chart : 0 < P.chartLength := (shapeParams_valid c rs data).chartLength_pos
  have r : 0 < ‖y‖ := norm_pos_iff.mpr (space_ne_zero offAxis)
  have hsq : 0 < ‖y‖^2 := pow_pos r 2
  have ht : chartCoord P y ∈ Set.Ioo (0 : ℝ) 1 := by
    have den := add_pos r chart
    exact ⟨div_pos r den, (div_lt_one den).2 (lt_add_of_pos_right _ chart)⟩
  have bad : ¬ ((y 0 = 0 ∧ y 1 = 0) ∧ k.azimuth ≠ 0) := by
    rintro ⟨⟨h0,h1⟩,_⟩
    exact offAxis.elim (fun h => h h0) (fun h => h h1)
  have phase := movedPhase_prepared c rs g k data b head q σ y
  dsimp only at phase
  simp only [ite_eq_right bad] at phase
  let jet (o : Fin 3) := movedChartSlope c rs data.val q k.phaseIndex o (chartCoord P y)
  have slope := movedSlopeJet_prepared c rs g k data b head q σ (chartCoord P y) (heightRatio y)
    y ht.1.le ht.2
  have smooth := movedRadialPhase_contDiffAt c rs data q hsq
  have hSlope := movedChartSlope_hasDerivAt c rs data q k.phaseIndex ht
  have packed := phasePackedHess_eval (layout c g) k b q σ P y v w
    ((κ.phaseIndex : ℝ)*phaseSlope P (chartCoord P y)) jet (keyPhase P κ σ y) hread phase slope
  rw [packed]
  exact phaseHessProgram_eval P κ σ y v w (jet 1) chart smooth offAxis hSlope

/-- The finite phase program on a gathered member produces both directional
values and the mixed Cartesian derivative of its decoded phase. -/
theorem memberPhaseHess_eval (c : Chart) (pre post : List Member) (rep : Member)
    (data : (certificate c (pre++rep::post)).witness) (q : Tensor (Vec c.parameters))
    (σ : ℝ) (y v w : Space) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    let rs := pre++rep::post
    let P := movedShapeParams c rs data.val q
    let κ := rep.paperKey
    let env : Tuple Tensor (MemberHessQuery c rep) :=
      .cons (memberData c pre rep post data.val) (.cons q (.cons (fun _ => σ)
        (.cons (vectorTensor y) (.cons (vectorTensor v) (.cons (vectorTensor w) .nil)))))
    (memberPhaseHess c rep).eval env =
      .cons (fun _ => keyPhase P κ σ y) (.cons (fun _ => fderiv ℝ (keyPhase P κ σ) y v)
        (.cons (fun _ => fderiv ℝ (keyPhase P κ σ) y w)
          (.cons (fun _ => fderiv ℝ (fun p => fderiv ℝ (keyPhase P κ σ) p w) y v) .nil))) := by
  cases rep with
  | nonaxis g k hm hr hp =>
    let rep := Member.nonaxis g k hm hr hp
    let localData := memberData c pre rep post data.val
    have head (i : ℕ) (hi : i < header c) :
        packedEntry localData 0 i = packedEntry data.val 0 i :=
      memberHeader c pre rep post data.val 0 i (by simpa only [Nat.zero_add] using hi)
    exact member_phase_packed c _ g k data localData head q σ y v w offAxis
      (memberChartLength c pre rep post data.val)
  | axis g high l j ht hx =>
    let rep := Member.axis g high l j ht hx
    let s := layout c g
    let k : Key := ⟨0,l,j,0,high⟩
    let localData := memberData c pre rep post data.val
    let m := (ProfileKey.Data s).shape.head!
    let base := block localData 0 m
    have read (i : ℕ) (hi : i < m) : packedEntry base 0 i = packedEntry localData 0 i := by
      have size : 0+m ≤ rep.localSize c := by change 0+m ≤ m+3+(c.originDegree+1); omega
      have sliceRead := slice_packedEntry (.here : Slot [rep.localData c] _)
        (.cons localData .nil) 0 size ⟨i,hi⟩
      change base (vecCoord ⟨i,hi⟩) = packedEntry localData 0 i at sliceRead
      have firstEntry : packedEntry base 0 i = base (vecCoord ⟨i,hi⟩) := by
        simp only [packedEntry,Nat.zero_add,dite_eq_left hi]
      exact firstEntry.trans sliceRead
    have head (i : ℕ) (hi : i < header c) :
        packedEntry base 0 i = packedEntry data.val 0 i := by
      have hm : i < m := by
        change i < header c + _ + _
        omega
      exact (read i hm).trans
        (memberHeader c pre rep post data.val 0 i (by simpa only [Nat.zero_add] using hi))
    have readL : vectorEntry base 0 = (shapeParams c (pre++rep::post) data.val).chartLength := by
      rw [show vectorEntry base 0 = vectorEntry localData 0 from read 0 (by
        change 0 < (((1+_+_)+2+_)+_)+_; omega)]
      exact memberChartLength c pre rep post data.val
    let inputs : Tuple Tensor [AxisData s c.originDegree,Vec s.parameters,R0,Vec 3,Vec 3,Vec 3] :=
      .cons localData (.cons q (.cons (fun _ => σ)
        (.cons (vectorTensor y) (.cons (vectorTensor v) (.cons (vectorTensor w) .nil)))))
    change ((axisHessPrefix s c.originDegree).pipeMaps (phasePackedHess s k)).eval inputs = _
    rw [TensorMap.pipeMaps_eval]
    exact member_phase_packed c _ g k data base head q σ y v w offAxis readL

end
end AlpogeBuckmaster.Translation.ProfileField
