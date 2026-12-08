import Translation.ReducedKeyInputs
import Translation.ReducedOriginJet
import Translation.ReducedJetBudget
import Translation.AppendBlock
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.ReducedJet
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
open ProfileKey (C0 C3 Layout Key AxisData Prepared block)
open private chartOperand axisOperands axisBaseInput AxisPrepared from Certificate.ReducedKeyJet
open private select_lift select_all from Translation.AppendBlock
open private axisOffset entry from Certificate.ProfileKey
open private originPolynomial from Translation.AxisKeyOrigin
open ComplexNode.CoordinateEvaluation (sum_scalar)
noncomputable section

abbrev ChartTable := [C3,C3,C3,C3,C3,C3]

def chartValues (f : Fin 3 → Formula) (v : AtomValues) : Tuple Tensor ChartTable :=
  let o (a b : ℕ) : Tensor C3 := fun u => ((f (u 0)).mixed a b).value v
  .cons (o 0 0) (.cons (o 1 0) (.cons (o 0 1) (.cons (o 2 0) (.cons (o 1 1) (.cons (o 0 2) .nil)))))

theorem order_le_two (a b : ℕ) (h : (a,b) ∈ [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]) : a + b ≤ 2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h <;> omega

/-- Exact nonaxis chart table on the two spline meshes and the physical
compact chart query, after the member's shared header has been prepared. -/
theorem nonaxisChart_from_prepared (s : Layout) (key : Key) (w : Tensor (ProfileKey.Data s)) (t x : ℝ)
    (y : Tensor (Vec 3)) (r sq : ℝ) (q : Tensor (Vec s.parameters)) (σ : ℝ)
    (a : (JetSpline.mesh s.radialT s.radialX).witness)
    (b : (JetSpline.mesh s.polarT s.polarX).witness)
    (ha : a.val = block w (ProfileKey.radial s) _) (hb : b.val = block w (ProfileKey.polar s) _)
    (hr : t ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc (-1) 1)
    (g : OriginProfile) (z : ℂ) (slope : SlopeInputs s) (value : ℕ → ℝ → ℝ)
    (smooth : SmoothChart (JetSpline.decode s.radialT s.radialX a.val)
      (JetSpline.decode s.polarT s.polarX b.val) g t x)
    (slopeMatch : (slope.eval (prepared s w t x y r sq q σ)) =
      .cons (fun _ => value 0 t) (.cons (fun _ => value 1 t) (.cons (fun _ => value 2 t) .nil))) :
    let f := nonaxis ((ProfileKey.azimuthOrder : ℤ)*key.azimuth) (key.extraLow+2) (key.extraHigh+1)
    let env := prepared s w t x y r sq q σ
    (chartJet f (chartOperand s slope)).eval env =
      chartValues f (decodedInputs (JetSpline.decode s.radialT s.radialX a.val)
        (JetSpline.decode s.polarT s.polarX b.val) g z value t x) := by
  intro f env
  apply chartJet_eval
  intro dt dx i orders src n m used
  have h := ((nonaxis_budget ((ProfileKey.azimuthOrder : ℤ)*key.azimuth)
    (key.extraLow+2) (key.extraHigh+1) i).mixed dt dx) src n m used
  exact chartOperand_eval s w t x y r sq q σ a b ha hb hr hx g z slope value smooth slopeMatch
    src n m h.1.1 h.1.2 (fun e _ => (by simpa only [Nat.zero_add] using h.2 e : n ≤ dt + dx).trans
      (order_le_two dt dx orders))

set_option maxHeartbeats 600000 in
private theorem axisCoefficient_eval (s : Layout) (d : ℕ) (whole : Bool) (slope : SlopeInputs s)
    (w : Tensor (AxisData s d)) (env : Tuple Tensor (Prepared s)) :
    scalarEntry ((axisOperands s d whole slope .axisCoefficient 0 0).eval (.cons w env)) =
      ⟨ShiftEnclosure.packedEntry w (axisOffset s) 0, ShiftEnclosure.packedEntry w (axisOffset s) 1⟩ := by
  let e : Tuple Tensor (AxisPrepared s d) := .cons w env
  let p := (entry (.here : Slot (AxisPrepared s d) _) (axisOffset s)).eval e
  let q := (entry (.here : Slot (AxisPrepared s d) _) (axisOffset s+1)).eval e
  have read (k : ℕ) (o : Coord []) :
      (entry (.here : Slot (AxisPrepared s d) _) (axisOffset s+k)).eval e o =
        ShiftEnclosure.packedEntry w (axisOffset s) k := by
    refine (ShiftEnclosure.readAt_eval _ _ e o).trans ?_
    simp only [ShiftEnclosure.packedEntry, Nat.zero_add, e, Tuple.get]
  change (∑ a : Coord [], ∑ b : Coord [], (⟨p a, q b⟩ : ℂ)) = _
  have pr (o) : p o = ShiftEnclosure.packedEntry w (axisOffset s) 0 := read 0 o
  have qi (o) : q o = ShiftEnclosure.packedEntry w (axisOffset s) 1 := read 1 o
  simp only [pr, qi, sum_scalar]

private theorem axisBaseInput_eval (s : Layout) (d : ℕ) (w : Tensor (AxisData s d))
    (env : Tuple Tensor (Prepared s)) : (axisBaseInput s d).eval (.cons w env) = env :=
  (select_lift w env _).trans (select_all env)

private theorem axisPassthrough_eval (s : Layout) (d : ℕ) (whole : Bool) (slope : SlopeInputs s)
    (w : Tensor (AxisData s d)) (env : Tuple Tensor (Prepared s)) (src : Source) (i j : ℕ)
    (ho : src ≠ .origin) (hc : src ≠ .axisCoefficient) :
    scalarEntry ((axisOperands s d whole slope src i j).eval (.cons w env)) =
      scalarEntry ((chartOperand s slope src i j).eval env) := by
  rw [axisOperands,TensorMap.pipeMaps_eval,axisBaseInput_eval]
  all_goals simp [ho,hc]

set_option maxHeartbeats 750000 in
/-- Exact axisymmetric chart table, including all required origin derivatives
from the compact polynomial in the same packed axis member. -/
theorem axisChart_from_prepared (s : Layout) (degree high : ℕ) (whole : Bool)
    (w : Tensor (ProfileKey.Data s)) (u : Tensor (AxisData s degree)) (t x : ℝ)
    (y : Tensor (Vec 3)) (r sq : ℝ) (q : Tensor (Vec s.parameters)) (σ : ℝ)
    (a : (JetSpline.mesh s.radialT s.radialX).witness)
    (b : (JetSpline.mesh s.polarT s.polarX).witness)
    (ha : a.val = block w (ProfileKey.radial s) _) (hb : b.val = block w (ProfileKey.polar s) _)
    (hr : t ∈ Set.Ico 0 1) (hx : x ∈ Set.Icc (-1) 1)
    (g : OriginProfile) (z : ℂ) (slope : SlopeInputs s) (value : ℕ → ℝ → ℝ)
    (origin : g = ProfileField.originShape whole (ShiftEnclosure.packedEntry u (axisOffset s) 2)
      (originPolynomial s degree u))
    (coef : z = ⟨ShiftEnclosure.packedEntry u (axisOffset s) 0, ShiftEnclosure.packedEntry u (axisOffset s) 1⟩)
    (wholeEdge : whole = true → ShiftEnclosure.packedEntry u (axisOffset s) 2 = 1)
    (smooth : SmoothChart (JetSpline.decode s.radialT s.radialX a.val)
      (JetSpline.decode s.polarT s.polarX b.val) g t x)
    (slopeMatch : (slope.eval (prepared s w t x y r sq q σ)) =
      .cons (fun _ => value 0 t) (.cons (fun _ => value 1 t) (.cons (fun _ => value 2 t) .nil))) :
    let f := axis (high+1)
    let env : Tuple Tensor (AxisPrepared s degree) := .cons u (prepared s w t x y r sq q σ)
    (chartJet f (axisOperands s degree whole slope)).eval env =
      chartValues f (decodedInputs (JetSpline.decode s.radialT s.radialX a.val)
        (JetSpline.decode s.polarT s.polarX b.val) g z value t x) := by
  intro f env
  apply chartJet_eval
  intro dt dx i orders src n m used
  have h := ((axis_budget (high+1) i).mixed dt dx) src n m used
  have common : t ∈ Set.Icc 0 1 := ⟨hr.1,hr.2.le⟩
  have eval (ho : src ≠ .origin) (hc : src ≠ .axisCoefficient) :
      scalarEntry ((chartOperand s slope src n m).eval (prepared s w t x y r sq q σ)) =
        decodedInputs (JetSpline.decode s.radialT s.radialX a.val)
          (JetSpline.decode s.polarT s.polarX b.val) g z value t x src n m := by
    exact chartOperand_eval s w t x y r sq q σ a b ha hb common hx g z slope value smooth slopeMatch
      src n m ho hc (fun e _ => (by simpa only [Nat.zero_add] using h.2 e : n ≤ dt + dx).trans
        (order_le_two dt dx orders))
  change scalarEntry ((axisOperands s degree whole slope src n m).eval env) = _
  cases src with
  | origin =>
    cases m with
    | zero =>
      rw [axisOperands, TensorMap.pipeMaps_eval]
      change scalarEntry ((originDerivative s degree n whole).eval (.cons u (.cons (fun _ => t) .nil))) = _
      have edge : g.edge = ShiftEnclosure.packedEntry u (axisOffset s) 2 := by
        rw [origin]
        cases whole <;> rfl
      have apart : t ≠ ShiftEnclosure.packedEntry u (axisOffset s) 2 := edge ▸ smooth.origin
      simpa only [scalarEntry,decodedInputs,origin] using originDerivative_eval s degree n whole u t wholeEdge hr.2 apart
    | succ m =>
      rw [axisOperands, TensorMap.pipeMaps_eval, axisBaseInput_eval]
      · rfl
      all_goals simp
  | axisCoefficient =>
    cases n with
    | zero =>
      cases m with
      | zero => exact (axisCoefficient_eval s degree whole slope u _).trans coef.symm
      | succ m =>
        rw [axisOperands, TensorMap.pipeMaps_eval, axisBaseInput_eval]
        · rfl
        all_goals simp
    | succ n =>
      cases m <;> rw [axisOperands, TensorMap.pipeMaps_eval, axisBaseInput_eval] <;> first | rfl | simp
  | radialCoordinate | heightCoordinate | slope | primary | secondary =>
    exact (axisPassthrough_eval s degree whole slope u (prepared s w t x y r sq q σ) _ _ _
      (by decide) (by decide)).trans (eval (by decide) (by decide))

end
end AlpogeBuckmaster.Translation.ReducedJet
