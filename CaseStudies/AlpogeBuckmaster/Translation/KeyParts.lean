import Translation.FieldClasses

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode
open private parts moved stepInputs jetInputs from Certificate.ProfileKey
noncomputable section

/-- The phase multiplier and scaled slope shared by both physical key branches. -/
abbrev movedPhase (s : Layout) (k : Key) : TensorMap (Prepared s) [C0,R0] :=
  pipeMaps (pairMaps (pipeMaps (stepInputs s) (StepPhase.evaluate s.stepCells s.stepDegree))
    (basePhase s k)) (moved k)

attribute [local irreducible] JetSpline.firstJet prepare

/-- Once chart preparation and phase evaluation are known, the two first jets
are read from the indicated coefficient blocks at the same chart point. -/
theorem parts_eval (s : Layout) (k : Key)
    (env : Tuple Tensor [Data s,Vec s.parameters,R0,Vec 3])
    (v : Tensor (Data s)) (t x : Tensor R0) (y : Tensor (Vec 3)) (r sq : Tensor R0)
    (q : Tensor (Vec s.parameters)) (σ : Tensor R0) (z : Tensor C0) (d : Tensor R0)
    (prepared : (prepare s).eval env = .cons v (.cons t (.cons x (.cons y
      (.cons r (.cons sq (.cons q (.cons σ .nil))))))))
    (phase : (movedPhase s k).eval ((prepare s).eval env) = .cons z (.cons d .nil)) :
    let jet (a b : JetSpline.Axis) (ha : 1 ≤ a.order) (hb : 1 ≤ b.order) (off : ℕ) :=
      ((JetSpline.firstJet a b ha hb).eval (.cons (block v off _) (.cons t (.cons x .nil)))).get .here
    (parts s k).eval env =
      .cons (jet s.radialT s.radialX s.radialT_order s.radialX_order (radial s))
      (.cons (jet s.polarT s.polarX s.polarT_order s.polarX_order (polar s))
      (.cons z (.cons d (.cons t (.cons x (.cons y (.cons r .nil))))))) := by
  intro jet
  rw [prepared] at phase
  let inputs : Tuple Tensor (Prepared s) := .cons v (.cons t (.cons x (.cons y
    (.cons r (.cons sq (.cons q (.cons σ .nil)))))))
  change (movedPhase s k).eval inputs = _ at phase
  unfold parts
  rw [TensorMap.pipeMaps_eval, prepared]
  change ((pairMaps _ (pairMaps (movedPhase s k) _)).eval inputs) = _
  simp only [pairMaps, pipeMaps, TensorMap.pairMaps_eval, phase]
  have jet_pipe (a b : JetSpline.Axis) (ha hb) (off : ℕ) :
      ((jetInputs s off (JetSpline.Data a b).shape.head!).pipeMaps
        (JetSpline.firstJet a b ha hb)).eval inputs =
      (JetSpline.firstJet a b ha hb).eval (.cons (block v off _) (.cons t (.cons x .nil))) :=
    TensorMap.pipeMaps_eval _ _ inputs
  rw [jet_pipe, jet_pipe]
  have singleton {u : TensorTy} (out : Tuple Tensor [u]) : out = .cons (out.get .here) .nil := by
    cases out with | cons a tail => cases tail; rfl
  rw [singleton ((JetSpline.firstJet s.radialT s.radialX _ _).eval _),
    singleton ((JetSpline.firstJet s.polarT s.polarX _ _).eval _)]
  rfl

end
end AlpogeBuckmaster.Translation.ProfileKey
