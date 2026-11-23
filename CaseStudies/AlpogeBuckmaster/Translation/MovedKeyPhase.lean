import Translation.ProfileAngle
import Translation.ProfileChart
import Translation.StepPhaseDerivative
import Translation.KeyParts
import Translation.MovedKeyPhaseParams

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode
open private moved stepInputs from Certificate.ProfileKey
noncomputable section

private theorem moved_eval (k : Key) (a da b db rate : ℝ) (z : ℂ) :
    (moved k).eval (.cons (fun _ => a) (.cons (fun _ => da) (.cons (fun _ => b)
      (.cons (fun _ => db) (.cons (fun _ => rate) (.cons (fun _ => z) .nil)))))) =
    .cons (fun _ => z * Complex.exp (↑((k.phaseIndex : ℝ) * (b+rate*a)) * Complex.I))
      (.cons (fun _ => (k.phaseIndex : ℝ) * (db+rate*da)) .nil) := by
  let θ := (k.phaseIndex : ℝ) * (b+rate*a)
  have phase : (⟨Real.cos θ,Real.sin θ⟩ : ℂ) = Complex.exp ((θ : ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  change (Tuple.cons (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      z * (⟨Real.cos θ,Real.sin θ⟩ : ℂ))
    (.cons (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (k.phaseIndex : ℝ) * (db+rate*da)) .nil) : Tuple Tensor [C0,R0]) = _
  simp [Coord,phase,θ]

private theorem stepInputs_eval (s : Layout) (v : Tensor (Data s)) (t x : Tensor R0)
    (y : Tensor (Vec 3)) (r sq : Tensor R0) (q : Tensor (Vec s.parameters)) (σ : Tensor R0) :
    (stepInputs s).eval (.cons v (.cons t (.cons x (.cons y (.cons r
      (.cons sq (.cons q (.cons σ .nil)))))))) =
    .cons (block v 0 (StepPhase.Data s.stepCells s.stepDegree).shape.head!) (.cons sq .nil) := rfl

end
end AlpogeBuckmaster.Translation.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ShiftEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (heightRatio)
open ProfileKey (MeshLayout Key Prepared movedPhase prepare azimuthOrder block)
open private moved from Certificate.ProfileKey
noncomputable section

private abbrev stepWidth (c : Chart) := (StepPhase.Data c.stepCells c.stepDegree).shape.head!

private theorem scaled_movedPhase (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) {s : ℝ} (hs : 0 ≤ s) :
    let P := shapeParams c rs w.val
    let step := stepPhase P.chartLength (StepPhase.decode c.stepCells c.stepDegree (stepData c rs w.val))
    let rate := phaseRate (decodedPhaseRate c rs w.val) (fun i => q (vecCoord i))
    2*s*deriv P.radialPhase s + rate*(2*s*deriv step s) =
      2*s*deriv (movedShapeParams c rs w.val q).radialPhase s := by
  intro P step rate
  rcases eq_or_lt_of_le hs with rfl | hp
  · simp
  have base := logPhase_hasDerivAt (A := packedEntry w.val 0 (stepWidth c))
    (denominator_pos c rs w) (by linarith [denominator_pos c rs w] : -(packedEntry w.val 0 (stepWidth c+1)) < s)
  have moving := StepPhase.stepPhase_hasDerivAt (stepWitness c rs w) hp
  change HasDerivAt P.radialPhase _ s at base
  change HasDerivAt step _ s at moving
  have moved := base.add (moving.const_mul rate)
  change HasDerivAt (movedShapeParams c rs w.val q).radialPhase _ s at moved
  rw [base.deriv,moving.deriv,moved.deriv]
  ring

private theorem tuple_eq {xs : List TensorTy} (a b : Tuple Tensor xs)
    (h : ∀ {x} (i : Slot xs x), a.get i = b.get i) : a = b := by
  induction a with
  | nil => cases b; rfl
  | cons f rest ih =>
    cases b with
    | cons g bs => exact congrArg₂ Tuple.cons (h .here) (ih bs (fun i => h (.next i)))

private theorem step_block (c : Chart) (rs : List Member) (w : Tensor (Data c rs))
    (v : Tensor (Vec n)) (fits : stepWidth c ≤ n)
    (head : ∀ i < header c, packedEntry v 0 i = packedEntry w 0 i) :
    block v 0 (stepWidth c) = stepData c rs w := by
  funext u
  let i : Fin (stepWidth c) := u 0
  have eta : vecCoord i = u := by funext a; exact Fin.cases rfl (fun j => Fin.elim0 j) a
  rw [← eta]
  have read := slice_packedEntry (.here : Slot [Vec n] _) (.cons v .nil) 0 (by simpa using fits) i
  change block v 0 (stepWidth c) (vecCoord i) = packedEntry v 0 i.val at read
  have hw : i.val < common c + (rs.map Member.width).sum := by
    change i.val < stepWidth c + 2 + c.parameters + (c.originDegree+2) + _
    have := i.isLt
    omega
  have hi : i.val < header c := by
    change i.val < stepWidth c + 2 + c.parameters
    have := i.isLt
    omega
  rw [read,head i.val hi]
  simp only [packedEntry,Nat.zero_add,dite_eq_left hw]
  exact (stepData_entry c rs w i ⟨i.val,hw⟩ rfl).symm

private theorem movedPhase_prepared (c : Chart) (rs : List Member) (g : MeshLayout) (k : Key)
    (w : (certificate c rs).witness) (v : Tensor (ProfileKey.Data (layout c g)))
    (head : ∀ i < header c, packedEntry v 0 i = packedEntry w.val 0 i)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    let P := movedShapeParams c rs w.val q
    let K : FieldKey := ⟨(k.azimuth,k.timeLabel),k.phaseIndex⟩
    let t := chartCoord P y
    let env : Tuple Tensor (Prepared (layout c g)) := .cons v (.cons (fun _ => t)
      (.cons (fun _ => heightRatio y) (.cons (vectorTensor y) (.cons (fun _ => ‖y‖)
        (.cons (fun _ => ‖y‖^2) (.cons q (.cons (fun _ => σ) .nil)))))))
    (movedPhase (layout c g) k).eval env =
      .cons (fun _ => if (y 0 = 0 ∧ y 1 = 0) ∧ k.azimuth ≠ 0 then 0 else keyPhase P K σ y)
        (.cons (fun _ => (k.phaseIndex : ℝ) * phaseSlope P t) .nil) := by
  intro P K t env
  let s := ‖y‖^2
  let base := decodedBasePhase c rs w.val
  let step := stepPhase P.chartLength (StepPhase.decode c.stepCells c.stepDegree (stepData c rs w.val))
  let rate := phaseRate (decodedPhaseRate c rs w.val) (fun i => q (vecCoord i))
  let z : ℂ := if (y 0 = 0 ∧ y 1 = 0) ∧ k.azimuth ≠ 0 then 0 else
    labelPhase azimuthOrder (k.azimuth,k.timeLabel) σ (pointAngle y)
  have baseOut (o : Coord []) := ProfileKey.basePhase_outputs (layout c g) k v (fun _ => t)
    (fun _ => heightRatio y) (vectorTensor y) (fun _ => ‖y‖) s q (fun _ => σ) o
  have a : packedEntry v 0 (stepWidth c) = packedEntry w.val 0 (stepWidth c) :=
    head _ (by change stepWidth c < stepWidth c + 2 + c.parameters; omega)
  have b : packedEntry v 0 (stepWidth c+1) = packedEntry w.val 0 (stepWidth c+1) :=
    head _ (by change stepWidth c + 1 < stepWidth c + 2 + c.parameters; omega)
  have baseEq : (ProfileKey.basePhase (layout c g) k).eval env =
      .cons (fun _ => base s) (.cons (fun _ => 2*s*deriv base s)
        (.cons (fun _ => rate) (.cons (fun _ => z) .nil))) := by
    apply tuple_eq
    intro x i
    funext o
    rcases i with _ | ⟨_ | ⟨_ | ⟨_ | i⟩⟩⟩
    · refine (baseOut o).1.trans ?_
      change logPhase (packedEntry v 0 (stepWidth c)) (packedEntry v 0 (stepWidth c+1)) s = base s
      rw [a,b]
      rfl
    · refine (baseOut o).2.trans ?_
      change 2*packedEntry v 0 (stepWidth c)*s/(packedEntry v 0 (stepWidth c+1)+s) = 2*s*deriv base s
      rw [a,b]
      exact logPhase_scaledSlope _ (denominator_pos c rs w) (sq_nonneg _)
    · refine (ProfileKey.basePhase_rate (layout c g) k v (fun _ => t) (fun _ => heightRatio y)
        (vectorTensor y) (fun _ => ‖y‖) (fun _ => s) q (fun _ => σ) o).trans ?_
      change phaseRate (fun i : Fin c.parameters => packedEntry v (stepWidth c+2) i.val)
        (fun i => q (vecCoord i)) = rate
      congr 1
      funext j
      have h {n : ℕ} (u : Tensor (Vec n)) : packedEntry u (stepWidth c+2) j.val =
          packedEntry u 0 (stepWidth c+2+j.val) := by simp only [packedEntry,Nat.zero_add]
      change packedEntry v (stepWidth c+2) j.val = packedEntry w.val (stepWidth c+2) j.val
      rw [h v,h w.val]
      apply head
      change stepWidth c+2+j.val < stepWidth c+2+c.parameters
      omega
    · exact ProfileKey.basePhase_labelPhase (layout c g) k v (fun _ => t) (fun _ => heightRatio y)
        (fun _ => ‖y‖) (fun _ => s) q σ y o
    · cases i
  have stepEq : block v 0 (stepWidth c) = stepData c rs w.val := by
    apply step_block c rs w.val v _ head
    change stepWidth c ≤ stepWidth c + 2 + c.parameters + _ + _
    omega
  have stepOut : (StepPhase.evaluate c.stepCells c.stepDegree).eval
      (.cons (stepData c rs w.val) (.cons (fun _ => s) .nil)) =
      .cons (fun _ => step s) (.cons (fun _ => 2*s*deriv step s) .nil) := by
    apply tuple_eq
    intro x i
    funext o
    rcases i with _ | ⟨_ | i⟩
    · exact StepPhase.evaluate_stepPhase (stepWitness c rs w) s o
    · exact StepPhase.evaluate_scaledDerivative (stepWitness c rs w) s o
    · cases i
  rw [movedPhase,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  rw [show _ = _ from ProfileKey.stepInputs_eval (layout c g) v (fun _ => t)
    (fun _ => heightRatio y) (vectorTensor y) (fun _ => ‖y‖) (fun _ => s) q (fun _ => σ)]
  change (moved k).eval (((StepPhase.evaluate c.stepCells c.stepDegree).eval
    (.cons (block v 0 (stepWidth c)) (.cons (fun _ => s) .nil))).append
      ((ProfileKey.basePhase (layout c g) k).eval env)) = _
  rw [stepEq,stepOut,baseEq]
  simp only [Tuple.append,ProfileKey.moved_eval]
  congr 1
  · funext o
    by_cases h : (y 0 = 0 ∧ y 1 = 0) ∧ k.azimuth ≠ 0
    · simp [z,h]
    · simp only [z,h,ite_false]
      change labelPhase azimuthOrder (k.azimuth,k.timeLabel) σ (pointAngle y) *
        Complex.exp (↑((k.phaseIndex : ℝ)*P.radialPhase s)*Complex.I) = keyPhase P K σ y
      have order : P.azimuthOrder = azimuthOrder := rfl
      rw [labelPhase,keyPhase,order,← Complex.exp_add]
      dsimp only [K,s]
      congr 1
      push_cast
      ring
  · congr 1
    funext o
    rw [phaseSlope,chartRadius_at_point P (shapeParams_valid c rs w).chartLength_pos]
    exact congrArg ((k.phaseIndex : ℝ) * ·) (scaled_movedPhase c rs w q (sq_nonneg _))

/-- The nonaxisymmetric key's moved phase and scaled slope at a Cartesian point.
The angular factor vanishes on the rotation axis. -/
theorem nonaxis_moved_phase (c : Chart) (pre post : List Member) (g : MeshLayout) (k : Key)
    (hm : k.azimuth ≠ 0) (hr : 2 ≤ g.radialT.order) (hp : 2 ≤ g.polarX.order)
    (w : (certificate c (pre++Member.nonaxis g k hm hr hp::post)).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    let rep := Member.nonaxis g k hm hr hp
    let rs := pre++rep::post
    let P := movedShapeParams c rs w.val q
    let v := memberData c pre rep post w.val
    let env := Tuple.cons v (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))
    (movedPhase (layout c g) k).eval ((prepare (layout c g)).eval env) =
      .cons (fun _ => if y 0 = 0 ∧ y 1 = 0 then 0 else keyPhase P rep.paperKey σ y)
        (.cons (fun _ => (k.phaseIndex : ℝ) * phaseSlope P (chartCoord P y)) .nil) := by
  intro rep rs P v env
  rw [prepare_nonaxis_member c pre post g k hm hr hp w.val q (fun _ => σ) y]
  have h := movedPhase_prepared c rs g k w v
    (fun i hi => memberHeader c pre rep post w.val 0 i (by simpa only [Nat.zero_add] using hi)) q σ y
  refine h.trans ?_
  have factor : (fun _ : Coord [] => if (y 0 = 0 ∧ y 1 = 0) ∧ k.azimuth ≠ 0 then 0
      else keyPhase P rep.paperKey σ y) =
    (fun _ => if y 0 = 0 ∧ y 1 = 0 then 0 else keyPhase P rep.paperKey σ y) := by
    funext o
    by_cases onAxis : y 0 = 0 ∧ y 1 = 0
    · rw [ite_eq_left ⟨onAxis,hm⟩,ite_eq_left onAxis]
    · rw [ite_eq_right (fun h => onAxis h.1),ite_eq_right onAxis]
  let tail : Tuple Tensor [R0] := .cons (fun _ => (k.phaseIndex : ℝ) * phaseSlope P (chartCoord P y)) .nil
  exact congrArg (fun f : Tensor ProfileKey.C0 => Tuple.cons f tail) factor

/-- The axisymmetric branch keeps its temporal and radial phase at every
Cartesian point, including the rotation axis and the origin. -/
theorem axis_moved_phase (c : Chart) (pre post : List Member) (g : MeshLayout)
    (high : ℕ) (l j : ℤ) (ht : 2 ≤ g.radialT.order) (hx : 2 ≤ g.radialX.order)
    (w : (certificate c (pre++Member.axis g high l j ht hx::post)).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    let rep := Member.axis g high l j ht hx
    let rs := pre++rep::post
    let s := layout c g
    let k : Key := ⟨0,l,j,0,high⟩
    let P := movedShapeParams c rs w.val q
    let v := block (memberData c pre rep post w.val) 0 (ProfileKey.Data s).shape.head!
    let env := Tuple.cons v (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))
    (movedPhase s k).eval ((prepare s).eval env) =
      .cons (fun _ => keyPhase P rep.paperKey σ y)
        (.cons (fun _ => (j : ℝ) * phaseSlope P (chartCoord P y)) .nil) := by
  intro rep rs s k P v env
  rw [prepare_axis_member c pre post g high l j ht hx w.val q (fun _ => σ) y]
  let m := (ProfileKey.Data s).shape.head!
  let u := memberData c pre rep post w.val
  have head (i : ℕ) (hi : i < header c) : packedEntry v 0 i = packedEntry w.val 0 i := by
    have hm : i < m := by
      change i < (stepWidth c+2+c.parameters)+_+_
      change i < stepWidth c + 2 + c.parameters at hi
      omega
    have size : 0+m ≤ rep.localSize c := by change 0+m ≤ m+3+(c.originDegree+1); omega
    have read := slice_packedEntry (.here : Slot [rep.localData c] _) (.cons u .nil) 0 size ⟨i,hm⟩
    change v (vecCoord ⟨i,hm⟩) = packedEntry u 0 i at read
    have readPrefix : packedEntry v 0 i = v (vecCoord ⟨i,hm⟩) := by
      simp only [packedEntry,Nat.zero_add]
      exact dite_eq_left hm
    exact readPrefix.trans (read.trans (memberHeader c pre rep post w.val 0 i
      (by simpa only [Nat.zero_add] using hi)))
  have h := movedPhase_prepared c rs g k w v head q σ y
  simp only [k,ne_eq,not_true_eq_false,and_false,ite_false] at h
  exact h

end
end AlpogeBuckmaster.Translation.ProfileField
