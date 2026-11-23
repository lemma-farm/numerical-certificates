import Translation.ReducedKeyChart
import Translation.ReducedFieldJet
import Translation.VelocityChartAE
import Auxiliary.MemberReducedDirectional
import Auxiliary.VelocityProduct

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CertCell (labelAzimuth)
open Breakdown.CellCert.GivenFields (heightRatio)
open ProfileKey (C3 Key AxisData Prepared radial polar block nonaxis_mesh_blocks axis_mesh_blocks)
open ReducedJet VelocityProduct
open ShiftEnclosure (packedEntry)
open private reducedDirectional from Certificate.MemberReducedHess
open private prepareAxis axisOperands chartOperand AxisPrepared from Certificate.ReducedKeyJet
open private axisOffset baseInputs from Certificate.ProfileKey
open private block_prefix from Translation.FieldClasses
open private axis_origin_data originPolynomial from Translation.AxisKeyOrigin
open private space_ne_zero from Translation.PressureEvaluation
noncomputable section

private def reducedInputs (c : Chart) (rep : Member) (b : Tensor (rep.localData c))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y v u : Space) :
    Tuple Tensor [rep.localData c,Vec c.parameters,R0,Vec 3,Vec 3,Vec 3] :=
  (memberInputs c rep b q σ y).append (.cons (ShiftEnclosure.vectorTensor v)
    (.cons (ShiftEnclosure.vectorTensor u) .nil))

private theorem reduced_of_chart (c : Chart) (pre : List Member) (rep : Member) (post : List Member)
    (w : (certificate c (pre++rep::post)).witness) (q : Tensor (Vec c.parameters)) (σ : ℝ) (y v u : Space)
    (H K : JetSpline) (f : Fin 3 → Formula)
    (m : TensorMap [rep.localData c,Vec c.parameters,R0,Vec 3] ChartTable)
    (off : y ≠ 0) (useMap : memberReducedHess c rep = reducedDirectional m)
    (budget : ∀ i, AtomBudget (fun _ => True) 0 (f i))
    (agree : ∀ t x, t ∈ Set.Ioo 0 1 →
      let P := movedShapeParams c (pre++rep::post) w.val q
      let A := ((givenJets c (pre++rep::post) w.val).data rep.paperKey).toAmp
      let s := slopeAt c (pre++rep::post) w.val q rep.paperKey.phaseIndex
      SmoothChart H K P.origin t x →
      ∀ i, (f i).value (decodedInputs H K P.origin A.axisCoef s t x) = reducedComps P rep.paperKey A t x i)
    (cell : let P := movedShapeParams c (pre++rep::post) w.val q
      SmoothChart H K P.origin (chartCoord P y) (heightRatio y))
    (table :
      let P := movedShapeParams c (pre++rep::post) w.val q
      let A := ((givenJets c (pre++rep::post) w.val).data rep.paperKey).toAmp
      let slope := slopeAt c (pre++rep::post) w.val q rep.paperKey.phaseIndex
      let V := decodedInputs H K P.origin A.axisCoef slope (chartCoord P y) (heightRatio y)
      m.eval (memberInputs c rep (memberData c pre rep post w.val) q σ y) = chartValues f V) :
    let P := movedShapeParams c (pre++rep::post) w.val q
    let A := ((givenJets c (pre++rep::post) w.val).data rep.paperKey).toAmp
    (memberReducedHess c rep).eval
      (reducedInputs c rep (memberData c pre rep post w.val) q σ y v u) =
      VelocityProduct.vectorTensor (fun i => Jet.atPoint (reducedField P rep.paperKey A i) y v u) ∧
      ∀ i, ContDiffAt ℝ 2 (reducedField P rep.paperKey A i) y := by
  intro P A
  let rs := pre++rep::post
  let w₀ := memberData c pre rep post w.val
  let slope := slopeAt c rs w.val q rep.paperKey.phaseIndex
  let V := decodedInputs H K P.origin A.axisCoef slope (chartCoord P y) (heightRatio y)
  have length : vectorEntry w₀ 0 = P.chartLength := memberChartLength c pre rep post w.val
  have jets (i : Fin 3) := reducedField_jet c rs w q rep.paperKey A H K y v u (f i) off i (budget i)
    (fun t x hS hC => agree t x hS hC i) cell
  have evaluation : (reducedDirectional m).eval (reducedInputs c rep w₀ q σ y v u) =
      VelocityProduct.vectorTensor (fun i => chartAt P y v u (f i) V) := by
    exact reducedDirectional_eval m P w₀ q σ y v u length _ _ _ _ _ _ table
  rw [useMap, evaluation]
  exact ⟨congrArg VelocityProduct.vectorTensor (funext fun i => (jets i).2.symm),
    fun i => (jets i).1⟩

set_option maxHeartbeats 950000 in
/-- The finite ordinary velocity member returns the reduced components and their
first and mixed second Cartesian directional derivatives on open chart cells. -/
theorem memberReducedHess_eval (c : Chart) (pre : List Member) (rep : Member) (post : List Member)
    (w : (certificate c (pre++rep::post)).witness) (q : Tensor (Vec c.parameters)) (σ : ℝ) (y v u : Space)
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0)
    (inside : let P := movedShapeParams c (pre++rep::post) w.val q
      let A := ((givenJets c (pre++rep::post) w.val).data rep.paperKey).toAmp
      VelocityChart.KeyInterior P A y)
    (edge : chartCoord (movedShapeParams c (pre++rep::post) w.val q) y ≠
      (movedShapeParams c (pre++rep::post) w.val q).origin.edge) :
    let P := movedShapeParams c (pre++rep::post) w.val q
    let A := ((givenJets c (pre++rep::post) w.val).data rep.paperKey).toAmp
    (memberReducedHess c rep).eval
      (reducedInputs c rep (memberData c pre rep post w.val) q σ y v u) =
      VelocityProduct.vectorTensor (fun i => Jet.atPoint (reducedField P rep.paperKey A i) y v u) ∧
      ∀ i, ContDiffAt ℝ 2 (reducedField P rep.paperKey A i) y := by
  have off := space_ne_zero offAxis
  cases rep with
  | nonaxis g key hm hr hp =>
    let rep := Member.nonaxis g key hm hr hp
    let rs := pre++rep::post
    let P := movedShapeParams c rs w.val q
    let A := ((givenJets c rs w.val).data rep.paperKey).toAmp
    let b := memberData c pre rep post w.val
    let s := layout c g
    let slope := slopeAt c rs w.val q key.phaseIndex
    let t := chartCoord P y
    let x := heightRatio y
    have hL : 0 < P.chartLength := (shapeParams_valid c rs w).chartLength_pos
    have it := chart_inside P hL off
    have ⟨_, ix⟩ := space_in_chart P hL y
    obtain ⟨hrw, hpw, ha, hb⟩ :=
      nonaxis_mesh_blocks s key hm hr hp (memberWitness c pre rep post w)
    let H := JetSpline.decode s.radialT s.radialX hrw.val
    let K := JetSpline.decode s.polarT s.polarX hpw.val
    have hH : H.toSpline = A.radial := by
      refine (congrArg (fun z => (JetSpline.decode s.radialT s.radialX z).toSpline) ha).trans ?_
      dsimp only [A]
      rw [givenJets_at]
      rfl
    have hK : K.toSpline = A.polar := by
      refine (congrArg (fun z => (JetSpline.decode s.polarT s.polarX z).toSpline) hb).trans ?_
      dsimp only [A]
      rw [givenJets_at]
      rfl
    have low : A.lowOrder = key.extraLow+2 := by dsimp only [A]; rw [givenJets_at]; rfl
    have high : A.highOrder = key.extraHigh+1 := by dsimp only [A]; rw [givenJets_at]; rfl
    have mEq : labelAzimuth P.azimuthOrder rep.paperKey.label = (ProfileKey.azimuthOrder : ℤ)*key.azimuth := by
      change key.azimuth * (ProfileKey.azimuthOrder : ℤ) = _
      exact mul_comm _ _
    have hsmooth : SmoothChart H K P.origin t x := by
      refine ⟨?_,?_,?_,?_,edge⟩
      · change t ∉ H.toSpline.mesh.tBreaks
        rw [hH]
        exact inside.1.1
      · change x ∉ H.toSpline.mesh.xBreaks
        rw [hH]
        exact inside.1.2
      · change t ∉ K.toSpline.mesh.tBreaks
        rw [hK]
        exact inside.2.1.1
      · change x ∉ K.toSpline.mesh.xBreaks
        rw [hK]
        exact inside.2.1.2
    let f := nonaxis ((ProfileKey.azimuthOrder : ℤ)*key.azimuth) (key.extraLow+2) (key.extraHigh+1)
    let slopeMap := ProfileKey.movedSlopeJet s key
    refine reduced_of_chart c pre rep post w q σ y v u H K f (nonaxisKey s key slopeMap) off rfl
      (fun i => (nonaxis_budget _ _ _ i).monotone (fun _ _ => trivial) le_rfl) ?_ hsmooth ?_
    · intro r z ri
      dsimp only
      intro cell i
      rw [show f i = nonaxis (labelAzimuth P.azimuthOrder rep.paperKey.label) A.lowOrder A.highOrder i by
        simp only [mEq,low,high,f]]
      exact nonaxis_eq_reducedComps P rep.paperKey A H K hm hH hK slope r z
        (slopeAt_zero c rs w q key.phaseIndex r ri) cell i
    · dsimp only
      have head (i : ℕ) (hi : i < header c) : packedEntry b 0 i = packedEntry w.val 0 i :=
        memberHeader c pre rep post w.val 0 i (by simpa only [Nat.zero_add] using hi)
      have slopeEq := movedSlopeJet_prepared c rs g key w b head q σ t x y it.1.le it.2
      have h := nonaxisChart_from_prepared s key b t x (ShiftEnclosure.vectorTensor y)
        ‖y‖ (‖y‖^2) q σ hrw hpw ha hb ⟨it.1.le,it.2.le⟩ ix P.origin A.axisCoef slopeMap slope hsmooth slopeEq
      let query : Tuple Tensor [ProfileKey.Data s,Vec s.parameters,R0,Vec 3] :=
        .cons b (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))
      have eqPrep : (ProfileKey.prepare s).eval query =
          prepared s b t x (ShiftEnclosure.vectorTensor y) ‖y‖ (‖y‖^2) q σ :=
        prepare_nonaxis_member c pre post g key hm hr hp w.val q (fun _ => σ) y
      change ((ProfileKey.prepare s).pipeMaps (chartJet f (chartOperand s slopeMap))).eval query = _
      rw [TensorMap.pipeMaps_eval, eqPrep]
      exact h
  | axis g high l j ht hx =>
    let rep := Member.axis g high l j ht hx
    let rs := pre++rep::post
    let P := movedShapeParams c rs w.val q
    let A := ((givenJets c rs w.val).data rep.paperKey).toAmp
    let b := memberData c pre rep post w.val
    let s := layout c g
    let width := (ProfileKey.Data s).shape.head!
    let b₀ := block b 0 width
    let key : Key := ⟨0,l,j,0,high⟩
    let slope := slopeAt c rs w.val q j
    let t := chartCoord P y
    let x := heightRatio y
    have hL : 0 < P.chartLength := (shapeParams_valid c rs w).chartLength_pos
    have it := chart_inside P hL off
    have ⟨_, ix⟩ := space_in_chart P hL y
    obtain ⟨hsw, hww, ha, hb⟩ :=
      axis_mesh_blocks s c.originDegree l j c.wholeOrigin ht hx (memberWitness c pre rep post w)
    let H := JetSpline.decode s.radialT s.radialX hsw.val
    let K := JetSpline.decode s.polarT s.polarX hww.val
    have hH : H.toSpline = A.stream := by
      refine (congrArg (fun z => (JetSpline.decode s.radialT s.radialX z).toSpline) ha).trans ?_
      dsimp only [A]
      rw [givenJets_at]
      rfl
    have hK : K.toSpline = A.swirl := by
      refine (congrArg (fun z => (JetSpline.decode s.polarT s.polarX z).toSpline) hb).trans ?_
      dsimp only [A]
      rw [givenJets_at]
      rfl
    have highEq : A.highOrder = high+1 := by dsimp only [A]; rw [givenJets_at]; rfl
    have hsmooth : SmoothChart H K P.origin t x := by
      refine ⟨?_,?_,?_,?_,edge⟩
      · change t ∉ H.toSpline.mesh.tBreaks
        rw [hH]
        exact inside.2.2.1.1
      · change x ∉ H.toSpline.mesh.xBreaks
        rw [hH]
        exact inside.2.2.1.2
      · change t ∉ K.toSpline.mesh.tBreaks
        rw [hK]
        exact inside.2.2.2.1
      · change x ∉ K.toSpline.mesh.xBreaks
        rw [hK]
        exact inside.2.2.2.2
    let f := axis (high+1)
    let slopeMap := ProfileKey.movedSlopeJet s key
    refine reduced_of_chart c pre rep post w q σ y v u H K f
      (axisKey s c.originDegree high c.wholeOrigin slopeMap) off rfl (axis_budget _) ?_ hsmooth ?_
    · intro r z ri
      dsimp only
      intro cell i
      rw [show f i = axis A.highOrder i by simp only [highEq,f]]
      exact axis_eq_reducedComps P rep.paperKey A H K rfl hH hK slope r z
        (slopeAt_zero c rs w q j r ri) cell i
    · dsimp only
      have size : width ≤ rep.localSize c := by change width ≤ width+3+(c.originDegree+1); omega
      have head (i : ℕ) (hi : i < header c) : packedEntry b₀ 0 i = packedEntry w.val 0 i := by
        have hwid : i < width := by change i < header c+_+_; omega
        have h := ShiftEnclosure.slice_packedEntry (.here : Slot [rep.localData c] _) (.cons b .nil) 0
          (by simpa only [Nat.zero_add] using size) ⟨i,hwid⟩
        change b₀ (vecCoord (⟨i,hwid⟩ : Fin width)) = packedEntry b 0 i at h
        rw [packedEntry, Nat.zero_add, dite_eq_left hwid]
        exact h.trans (memberHeader c pre rep post w.val 0 i (by simpa only [Nat.zero_add] using hi))
      have slopeEq := movedSlopeJet_prepared c rs g key w b₀ head q σ t x y it.1.le it.2
      have hPrimary : hsw.val = block b₀ (radial s) _ :=
        ha.trans (block_prefix b width (radial s) (JetSpline.Data s.radialT s.radialX).shape.head!
          size (Nat.le_add_right _ _)).symm
      have hSecondary : hww.val = block b₀ (polar s) _ :=
        hb.trans (block_prefix b width (polar s) (JetSpline.Data s.polarT s.polarX).shape.head! size le_rfl).symm
      obtain ⟨aa,ee,gg⟩ := axis_origin_data c pre post g high l j ht hx w
      have origin : P.origin = originShape c.wholeOrigin
          (packedEntry b (axisOffset s) 2) (originPolynomial s c.originDegree b) := by
        have e : packedEntry b (axisOffset s) 2 = originEdge c rs w.val := ee
        have g : originPolynomial s c.originDegree b = originCoefficients c rs w.val := gg
        exact congrArg₂ (originShape c.wholeOrigin) e.symm g.symm
      have wholeEdge (wh : c.wholeOrigin = true) : packedEntry b (axisOffset s) 2 = 1 :=
        ee.trans ((origin_edge_checks c rs w).2.2 wh)
      have result := axisChart_from_prepared s c.originDegree high c.wholeOrigin b₀ b t x
        (ShiftEnclosure.vectorTensor y) ‖y‖ (‖y‖^2) q σ hsw hww hPrimary hSecondary
        ⟨it.1.le,it.2⟩ ix P.origin A.axisCoef slopeMap slope origin aa.symm wholeEdge hsmooth slopeEq
      let query : Tuple Tensor [AxisData s c.originDegree,Vec s.parameters,R0,Vec 3] :=
        .cons b (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))
      have prepEq : (prepareAxis s c.originDegree).eval query =
          .cons b (prepared s b₀ t x (ShiftEnclosure.vectorTensor y) ‖y‖ (‖y‖^2) q σ) := by
        unfold prepareAxis
        rw [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
        have eq : (ProfileKey.prepare s).eval
            (.cons b₀ (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))) =
            prepared s b₀ t x (ShiftEnclosure.vectorTensor y) ‖y‖ (‖y‖^2) q σ :=
          prepare_axis_member c pre post g high l j ht hx w.val q (fun _ => σ) y
        change Tuple.cons b ((ProfileKey.prepare s).eval
          (.cons b₀ (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))) = _
        exact congrArg (fun env : Tuple Tensor (Prepared s) => Tuple.cons b env) eq
      change ((prepareAxis s c.originDegree).pipeMaps (chartJet f (axisOperands s c.originDegree c.wholeOrigin slopeMap))).eval query = _
      rw [TensorMap.pipeMaps_eval, prepEq]
      exact result

end
end AlpogeBuckmaster.Translation.ProfileField
