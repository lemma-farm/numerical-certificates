import Translation.AxisKeyComponents
import Translation.AxisKeyOrigin
import Translation.AxisKeyTensor
import Translation.CartesianKey
import Translation.KeyParts
import Translation.MovedKeyPhase

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio)
open ProfileKey
open private baseInputs parts origin streamReduced cartesian Parts from Certificate.ProfileKey
open private block_prefix from Translation.FieldClasses
noncomputable section

set_option maxHeartbeats 1000000 in
private theorem axisEvaluate_parts (s : Layout) (d high : ℕ) (l j : ℤ) (whole : Bool)
    (ht : 2 ≤ s.radialT.order) (hx : 2 ≤ s.radialX.order)
    (v : Tensor (AxisData s d)) (q : Tensor (Vec s.parameters)) (σ : Tensor R0) (y : Tensor (Vec 3))
    (stream swirl : Tensor C3) (phase : Tensor C0) (slope t x r : Tensor R0)
    (h :
      (parts s ⟨0,l,j,0,high⟩).eval (.cons (block v 0 (ProfileKey.Data s).shape.head!)
        (.cons q (.cons σ (.cons y .nil)))) =
        .cons stream (.cons swirl (.cons phase (.cons slope (.cons t (.cons x (.cons y
          (.cons r .nil)))))))) :
    (axisEvaluate s d high l j whole ht hx).eval (.cons v (.cons q (.cons σ (.cons y .nil)))) =
      cartesian.eval ((streamReduced high).eval
        (((.cons stream (.cons swirl (.cons phase (.cons slope (.cons t
          (.cons x (.cons y (.cons r .nil))))))) : Tuple Tensor Parts).append
            ((origin s d whole).eval (.cons v (.cons t .nil)))))) := by
  unfold axisEvaluate
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  have base : (baseInputs s d).eval (.cons v (.cons q (.cons σ (.cons y .nil)))) =
      .cons (block v 0 (ProfileKey.Data s).shape.head!) (.cons q (.cons σ (.cons y .nil))) := rfl
  rw [base, h]
  rfl

private theorem axisCartesian (P : ShapeParams) (K : FieldKey) (A : KeyAmp)
    (high : ℕ) (σ : ℝ) (y : Space) (stream swirl : Tensor C3)
    (hK : K.label.1 = 0) (hA : A.highOrder = high+1)
    (hg : DifferentiableAt ℝ P.origin.eval (chartCoord P y))
    (hd : DifferentiableAt ℝ (fun u : ℝ => A.stream.evalHalf u (heightRatio y)) (chartCoord P y))
    (he : DifferentiableAt ℝ (fun u : ℝ => A.stream.evalHalf (chartCoord P y) u) (heightRatio y))
    (hs0 : stream (vecCoord 0) = A.stream.evalHalf (chartCoord P y) (heightRatio y))
    (hs1 : stream (vecCoord 1) =
      deriv (fun u : ℝ => A.stream.evalHalf u (heightRatio y)) (chartCoord P y))
    (hs2 : stream (vecCoord 2) =
      deriv (fun u : ℝ => A.stream.evalHalf (chartCoord P y) u) (heightRatio y))
    (hw0 : swirl (vecCoord 0) = A.swirl.evalHalf (chartCoord P y) (heightRatio y)) :
    let t := chartCoord P y
    let x := heightRatio y
    let phase := keyPhase P K σ y
    let slope := (K.phaseIndex : ℝ) * phaseSlope P t
    let inputs : Tuple Tensor (Parts ++ [C0,R0,R0]) := .cons stream (.cons swirl (.cons (fun _ => phase)
      (.cons (fun _ => slope) (.cons (fun _ => t) (.cons (fun _ => x)
        (.cons (ShiftEnclosure.vectorTensor y) (.cons (fun _ => ‖y‖)
          (.cons (fun _ => A.axisCoef) (.cons (fun _ => P.origin.eval t)
            (.cons (fun _ => deriv P.origin.eval t) .nil))))))))))
    cartesian.eval ((streamReduced high).eval inputs) =
      .cons (fun u => keyVector P K A σ y (u 0)) .nil := by
  intro t x phase slope inputs
  let g := P.origin.eval t
  let dg := deriv P.origin.eval t
  let f := A.stream.evalHalf t x + A.axisCoef * (↑(g*x) : ℂ)
  let ft := deriv (fun u : ℝ => A.stream.evalHalf u x) t + A.axisCoef * (↑(dg*x) : ℂ)
  let fx := deriv (fun u : ℝ => A.stream.evalHalf t u) x + A.axisCoef * (g : ℂ)
  let p : ℝ := t*(1-t)^(high+1)
  let dp : ℝ := (1-t)^(high+1)-(↑(high+1) : ℝ)*t*(1-t)^high
  let ur := (p : ℂ) * ((↑(2*x) : ℂ)*f-(↑(1-x^2 : ℝ) : ℂ)*fx)
  let up := -((↑(t*(1-t)) : ℂ)*((dp : ℂ)*f+(p : ℂ)*ft)+(⟨2,slope⟩ : ℂ)*(p : ℂ)*f)
  let uz := (p : ℂ) * A.swirl.evalHalf t x
  have h := streamReduced_eval high stream swirl (fun _ => phase) slope t x
    (ShiftEnclosure.vectorTensor y) (fun _ => ‖y‖) A.axisCoef g dg
  have h' : (streamReduced high).eval inputs =
      .cons (fun _ => ur) (.cons (fun _ => up) (.cons (fun _ => uz)
        (.cons (fun _ => phase) (.cons (fun _ => x) (.cons (ShiftEnclosure.vectorTensor y)
          (.cons (fun _ => ‖y‖) .nil)))))) := by
    simpa only [hs0, hs1, hs2, hw0] using h
  refine (congrArg cartesian.eval h').trans ?_
  let result := cartesian.eval (.cons (fun _ => ur) (.cons (fun _ => up) (.cons (fun _ => uz)
    (.cons (fun _ => phase) (.cons (fun _ => x) (.cons (ShiftEnclosure.vectorTensor y)
      (.cons (fun _ => ‖y‖) .nil)))))))
  change result = _
  have result_eq : result = .cons (result.get .here) .nil := by
    generalize result = out
    cases out with | cons v tail => cases tail; rfl
  refine result_eq.trans (congrArg (fun z => Tuple.cons z .nil) ?_)
  funext u
  let i : Fin 3 := u 0
  have coord : u = vecCoord i := by
    funext a
    exact Fin.cases rfl (fun b => Fin.elim0 b) a
  have hr := cartesian_eval ur up uz phase y i
  have hred := axis_reducedComps P K A high t x hK hA hg hd he
  calc
    result.get .here u = result.get .here (vecCoord i) := congrArg _ coord
    _ = _ := hr
    _ = keyVector P K A σ y i := by
      rw [keyVector]
      change _ = keyPhase P K σ y *
        (reducedComps P K A t x 0 * _ + reducedComps P K A t x 1 * _ + reducedComps P K A t x 2 * _)
      rw [hred] <;> rfl

set_option maxHeartbeats 1400000 in
/-- The axis evaluator on a gathered representative is the paper's key
vector for the same field witness and parameter query at every spatial point. -/
theorem axisEvaluate_member (c : Chart) (pre post : List Member) (g : MeshLayout)
    (high : ℕ) (l j : ℤ) (ht : 2 ≤ g.radialT.order) (hx : 2 ≤ g.radialX.order)
    (w : (certificate c (pre++Member.axis g high l j ht hx::post)).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    let rep := Member.axis g high l j ht hx
    let rs := pre++rep::post
    let s := layout c g
    let v := memberData c pre rep post w.val
    let A := ((givenJets c rs w.val).data rep.paperKey).toAmp
    let P := movedShapeParams c rs w.val q
    (axisEvaluate s c.originDegree high l j c.wholeOrigin ht hx).eval
      (.cons v (.cons q (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))) =
      .cons (fun u => keyVector P rep.paperKey A σ y (u 0)) .nil := by
  intro rep rs s v A P
  let t := chartCoord P y
  let x := heightRatio y
  let m := (ProfileKey.Data s).shape.head!
  let vbase := block v 0 m
  let key : Key := ⟨0,l,j,0,high⟩
  let point := ShiftEnclosure.vectorTensor y
  let args : Tuple Tensor [ProfileKey.Data s,Vec s.parameters,R0,Vec 3] := .cons vbase (.cons q (.cons (fun _ => σ) (.cons point .nil)))
  have hp := (shapeParams_valid c rs w).chartLength_pos
  have ht' : t < 1 := (div_lt_one (add_pos_of_nonneg_of_pos (norm_nonneg y) hp)).mpr
    (lt_add_of_pos_right _ hp)
  have hprep : (prepare s).eval args =
      .cons vbase (.cons (fun _ => t) (.cons (fun _ => x) (.cons point (.cons (fun _ => ‖y‖)
        (.cons (fun _ => ‖y‖^2) (.cons q (.cons (fun _ => σ) .nil))))))) :=
    prepare_axis_member c pre post g high l j ht hx w.val q (fun _ => σ) y
  have hphase : (movedPhase s key).eval ((prepare s).eval args) =
      .cons (fun _ => keyPhase P rep.paperKey σ y)
        (.cons (fun _ => (j : ℝ) * phaseSlope P t) .nil) :=
    axis_moved_phase c pre post g high l j ht hx w q σ y
  have hparts := parts_eval s key _ _ _ _ _ _ _ _ _ _ _ hprep hphase
  have size : m ≤ (AxisData s c.originDegree).shape.head! := by
    change m ≤ m+3+(c.originDegree+1)
    omega
  have streamBlock := block_prefix v m (radial s) (JetSpline.Data g.radialT g.radialX).shape.head!
    size (show radial s + (JetSpline.Data g.radialT g.radialX).shape.head! ≤ m
      from Nat.le_add_right _ _)
  have swirlBlock := block_prefix v m (polar s) (JetSpline.Data g.polarT g.polarX).shape.head!
    size (show polar s + (JetSpline.Data g.polarT g.polarX).shape.head! ≤ m from le_rfl)
  dsimp only [vbase] at hparts
  erw [streamBlock, swirlBlock] at hparts
  let stream := ((JetSpline.firstJet g.radialT g.radialX g.radialT_order g.radialX_order).eval
    (.cons (block v (radial s) _) (.cons (fun _ => t) (.cons (fun _ => x) .nil)))).get .here
  let swirl := ((JetSpline.firstJet g.polarT g.polarX g.polarT_order g.polarX_order).eval
    (.cons (block v (polar s) _) (.cons (fun _ => t) (.cons (fun _ => x) .nil)))).get .here
  change (parts s ⟨0,l,j,0,high⟩).eval args =
    .cons stream (.cons swirl (.cons (fun _ => keyPhase P rep.paperKey σ y)
      (.cons (fun _ => (j : ℝ) * phaseSlope P t) (.cons (fun _ => t) (.cons (fun _ => x)
        (.cons point (.cons (fun _ => ‖y‖) .nil))))))) at hparts
  have horigin := axis_origin_member c pre post g high l j ht hx w t ht'
  have hwhole := (origin_edge_checks c rs w).2.2
  have hg : DifferentiableAt ℝ P.origin.eval t :=
    (originShape_hasDerivAt c.wholeOrigin (originEdge c rs w.val) t
      (originCoefficients c rs w.val) hwhole ht').differentiableAt
  obtain ⟨hdt, hdx⟩ := axis_stream_differentiable c pre post g high l j ht hx w y
  have hA : A.highOrder = high+1 := by
    dsimp only [A]
    rw [givenJets_at]
    rfl
  obtain ⟨⟨hs0, hs1, hs2⟩, hw0, _, _⟩ := axis_firstJets c pre post g high l j ht hx w y
  change stream (vecCoord 0) = A.stream.evalHalf t x at hs0
  change stream (vecCoord 1) = deriv (fun u : ℝ => A.stream.evalHalf u x) t at hs1
  change stream (vecCoord 2) = deriv (fun u : ℝ => A.stream.evalHalf t u) x at hs2
  change swirl (vecCoord 0) = A.swirl.evalHalf t x at hw0
  let phase := keyPhase P rep.paperKey σ y
  let slope := (j : ℝ) * phaseSlope P t
  let inputs : Tuple Tensor Parts := .cons stream (.cons swirl (.cons (fun _ => phase)
    (.cons (fun _ => slope) (.cons (fun _ => t) (.cons (fun _ => x)
      (.cons point (.cons (fun _ => ‖y‖) .nil)))))))
  have heval := axisEvaluate_parts s c.originDegree high l j c.wholeOrigin ht hx v q (fun _ => σ)
    point stream swirl (fun _ => phase) (fun _ => slope) (fun _ => t) (fun _ => x) (fun _ => ‖y‖) hparts
  have h := congrArg (fun os : Tuple Tensor [C0,R0,R0] =>
    cartesian.eval ((streamReduced high).eval (inputs.append os))) horigin
  exact heval.trans (h.trans
    (axisCartesian P rep.paperKey A high σ y stream swirl rfl hA hg hdt hdx hs0 hs1 hs2 hw0))

end
end AlpogeBuckmaster.Translation.ProfileField
