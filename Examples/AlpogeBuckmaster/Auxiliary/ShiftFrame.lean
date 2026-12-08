import Auxiliary.StiffNorm
import Auxiliary.ShiftMesh
import Auxiliary.FrameWitness

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode
noncomputable section

attribute [local irreducible] collectScalars

def planes (s : Layout) (w : Tensor (Data s)) : Tensor (Frame.Data s.chart.parameters) :=
  (framePlanes s (.here : Slot [Data s] _)).eval (.cons w .nil)

def adjointFlags (s : Layout) : Tensor (Flags s.chart.parameters) := (flags s).eval (.nil : Tuple Tensor [])

private theorem flagEntry_eval (js : List (Fin k)) (i : Expr V .int)
    (env : ∀ {a}, V a → Scalar a) (j : Fin k) (hi : i.eval env = (j.val : ℤ)) :
    (flagEntry js i).eval env = (js.count j : ℤ) := by
  induction js with
  | nil => rfl
  | cons l js ih =>
    change (if i.eval env - (l.val : ℤ) = 0 then 1 else 0) + (flagEntry js i).eval env = _
    rw [ih,hi]
    by_cases e : j=l
    · subst l; simp [add_comm]
    · simp [sub_eq_zero,e,Ne.symm e,Fin.ext_iff.symm]

theorem adjointFlags_eval (s : Layout) (j : Fin s.chart.parameters) :
    adjointFlags s (vecCoord j) = if s.adjoint j then 1 else 0 := by
  unfold adjointFlags flags
  change (flagEntry _ _).eval _ = _
  rw [flagEntry_eval _ _ _ j rfl]
  cases h : s.adjoint j with
  | true => simp [List.count_filter h,List.count_finRange]
  | false =>
    have miss : j ∉ (List.finRange s.chart.parameters).filter s.adjoint := by simp [h]
    simp [List.count_eq_zero_of_not_mem miss]

theorem adjointSet_eq (s : Layout) :
    Parameters.adjointSet (adjointFlags s) = Finset.univ.filter (fun j => s.adjoint j = true) := by
  ext j
  cases h : s.adjoint j <;> simp [Parameters.adjointSet,adjointFlags_eval,h]

private def frameTest (s : Layout) (x : Fin s.chart.parameters → ℝ) (ε : ℝ) : Tuple Tensor (Tests s) :=
  .cons (fun _ => ε) (.cons (fun u => x (u 0)) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))

private theorem frameArgs_eval (s : Layout) (w : Tensor (Data s)) (x : Fin s.chart.parameters → ℝ) (ε : ℝ) :
    (frameArgs s).eval (.cons w (frameTest s x ε)) =
      .cons (planes s w) (.cons (adjointFlags s) (.cons (fun _ => packedEntry w 0 ScalarField.stiffNorm.column)
        (.cons (fun u => x (u 0)) (.cons (fun _ => ε) .nil)))) := by
  let args := Tuple.cons w (frameTest s x ε)
  let slot : Slot (Data s :: Tests s) (Data s) := .here
  let b := (readAt slot ScalarField.stiffNorm.column).eval args
  have hb : b = fun _ => packedEntry w 0 ScalarField.stiffNorm.column :=
    funext (readAt_eval slot _ args)
  change Tuple.cons (planes s w) (.cons (adjointFlags s) (.cons b _)) = _
  rw [hb]
  rfl

attribute [local irreducible] Region.Mem

set_option maxHeartbeats 1800000 in
private theorem framePass (s : Layout) (w : (certificate s).witness) (x : Fin s.chart.parameters → ℝ)
    (ε : ℝ) (he : 0 < ε) :
    let p := planes s w.val
    let a := adjointFlags s
    let b := packedEntry w.val 0 ScalarField.stiffNorm.column
    (Frame.certificate s.chart.parameters).conclusion.Mem p (.cons (fun _ => ε) .nil) ∧
      ∀ o, 0 < ((Parameters.stiffNorm s.chart.parameters).eval
        (Parameters.stiffArguments a (Frame.decode p 0) b x ε)).get .here o := by
  have hp : (certificate s).premise.Mem w.val (frameTest s x ε) := by
    unfold Region.Mem
    exact ⟨fun _ => he,trivial⟩
  have hc := w.property _ hp
  simp only [certificate, Region.inter_mem] at hc
  have hf : (frameChecks s).Mem w.val (frameTest s x ε) := hc.2.2.2.1
  unfold Region.Mem at hf
  change allPositive [[],[]] ((TensorMap.pipeMaps (frameArgs s) (TensorMap.pairMaps
    (TensorMap.pipeMaps (inverseArgs s) (Frame.certificate s.chart.parameters).conclusion.residuals)
    (TensorMap.pipeMaps (normArgs s) (Parameters.stiffNorm s.chart.parameters)))).eval (.cons w.val (frameTest s x ε))) at hf
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, frameArgs_eval] at hf
  constructor
  · unfold Region.Mem
    exact ⟨hf.1,trivial⟩
  · exact hf.2.1

/-- Both frame properties read the same first plane. The second plane provides
its inverse, and the stiff inequality is tested on every free vector. -/
theorem frame_bounds (s : Layout) (w : (certificate s).witness) :
    let F := frameMatrix (Frame.decode (planes s w.val) 0)
    let A := Finset.univ.filter (fun j => s.adjoint j = true)
    let bound := packedEntry w.val 0 ScalarField.stiffNorm.column
    IsUnit F ∧ ∀ x : Fin s.chart.parameters → ℝ,
      (∑ j ∈ Aᶜ, (∑ i, F i j * x i)^2) ≤ bound^2 * ∑ i, x i^2 := by
  intro F A bound
  constructor
  · apply Frame.decoded_frame_unit (⟨planes s w.val, ?_⟩ : (Frame.certificate s.chart.parameters).witness)
    intro xs
    cases xs with | cons eps xs =>
    cases xs
    intro hp
    let o : Coord [] := fun i => Fin.elim0 i
    have he : 0 < eps o := by unfold Region.Mem at hp; exact hp.1 o
    have same : (fun _ : Coord [] => eps o) = eps := by
      funext u
      exact congrArg eps (by funext j; exact Fin.elim0 j)
    simpa only [same] using (framePass s w (fun _ => 0) (eps o) he).1
  · intro x
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have h := (framePass s w x ε he).2 (fun i => Fin.elim0 i)
    rw [Parameters.stiffNorm_eval] at h
    rw [adjointSet_eq] at h
    dsimp only [bound,F,A,frameMatrix]
    exact h

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
