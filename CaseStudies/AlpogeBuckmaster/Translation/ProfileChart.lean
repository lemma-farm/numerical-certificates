import Certificate.ProfileKey
import Auxiliary.ShiftPoints
import Translation.MemberPhase
import Translation.OriginShape
import Translation.FieldClasses

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode ShiftEnclosure
noncomputable section

/-- Preparation of a physical query reads its chart length from entry zero
and passes the Euclidean norm, squared norm and height ratio to the key. -/
theorem prepare_space (l : Layout) (w : Tensor (Data l)) (q : Tensor (Vec l.parameters))
    (σ : Tensor R0) (y : Space3) (length : ℝ) (hL : vectorEntry w 0 = length) :
    let v : Tensor (Vec 3) := fun u => y (u 0)
    let env : Tuple Tensor [Data l,Vec l.parameters,R0,Vec 3] := .cons w (.cons q (.cons σ (.cons v .nil)))
    (prepare l).eval env = .cons w (.cons (fun _ => ‖y‖/(‖y‖+length))
      (.cons (fun _ => y 2/‖y‖) (.cons v (.cons (fun _ => ‖y‖)
        (.cons (fun _ => ‖y‖^2) (.cons q (.cons σ .nil))))))) := by
  subst length
  intro v env
  let L : Tensor R0 := fun _ => ∑ i : Coord [(Data l).shape.head!],
    ((if ((i 0).val : ℤ)-0=0 then 1 else 0 : ℤ) : ℝ)*w i
  let sq : Tensor R0 := fun _ => ∑ i : Coord [3], (v i)^2
  let r : Tensor R0 := fun _ => ∑ a : Coord [], Real.sqrt (sq a)
  let t : Tensor R0 := fun _ => ∑ a : Coord [], ∑ b : Coord [], r a/(r a+L b)
  let x : Tensor R0 := fun _ => ∑ i : Coord [3], ∑ a : Coord [],
    ((if ((i 0).val : ℤ)-2=0 then 1 else 0 : ℤ) : ℝ)*v i/r a
  change Tuple.cons w (.cons t (.cons x (.cons v (.cons r (.cons sq (.cons q (.cons σ .nil))))))) = _
  have length (a : Coord []) : L a = vectorEntry w 0 := sum_delta_vector w 0
  have square (a : Coord []) : sq a = ‖y‖^2 :=
    normSq_eval (.here : Slot [Vec 3] _) (.cons v .nil) y (fun _ => rfl) a
  have radius (a : Coord []) : r a = ‖y‖ := by
    simp [r, square, Coord, Real.sqrt_sq (norm_nonneg y)]
  have time (a : Coord []) : t a = ‖y‖/(‖y‖+vectorEntry w 0) := by simp [t,radius,length,Coord]
  have height (a : Coord []) : x a = y 2/‖y‖ := by
    have single (a : ℝ) : (∑ _ : Coord [], a) = a := by simp [Coord]
    simp only [x,radius,single]
    rw [← Finset.sum_div]
    exact congrArg (fun u : ℝ => u/‖y‖) (sum_delta_vector_fin v (2 : Fin 3))
  rw [show t = _ from funext time, show x = _ from funext height,
    show r = _ from funext radius, show sq = _ from funext square]

end
end AlpogeBuckmaster.Translation.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape ProfileKey
open Breakdown.CellCert.GivenFields (heightRatio)
noncomputable section

private theorem entry_fin (u : Tensor (Vec n)) (i : Fin n) :
    vectorEntry u i.val = u (vecCoord i) := dif_pos i.isLt

/-- Every representative's zeroth slot is the decoded field's chart length. -/
theorem memberChartLength (c : Chart) (pre : List Member) (rep : Member) (post : List Member)
    (w : Tensor (Data c (pre++rep::post))) :
    vectorEntry (memberData c pre rep post w) 0 = (shapeParams c (pre++rep::post) w).chartLength := by
  let rs := pre++rep::post
  let sw := stepData c rs w
  let stepN := (StepPhase.Data c.stepCells c.stepDegree).shape.head!
  have hs : 0 < stepN := by change 0 < 1+_+_; omega
  have hw : 0 < (Data c rs).shape.head! := by
    change 0 < ((stepN+2+c.parameters)+(c.originDegree+2))+_; omega
  have fromMember := memberHeader c pre rep post w 0 0 (by change 0 < stepN+2+c.parameters; omega)
  change vectorEntry (memberData c pre rep post w) 0 = vectorEntry w 0 at fromMember
  have length : (shapeParams c rs w).chartLength = vectorEntry sw 0 := sum_delta_vector sw 0
  rw [fromMember,length]
  exact (entry_fin w ⟨0,hw⟩).trans ((stepData_entry c rs w ⟨0,hs⟩ ⟨0,hw⟩ rfl).symm.trans
    (entry_fin sw ⟨0,hs⟩).symm)

/-- Chart preparation on a gathered key uses exactly the authors' coordinates
at the input point, with the radius, parameter and time shared by both jets. -/
theorem prepare_nonaxis_member (c : Chart) (pre post : List Member) (g : MeshLayout) (k : Key)
    (hm : k.azimuth ≠ 0) (hr : 2 ≤ g.radialT.order) (hp : 2 ≤ g.polarX.order)
    (w : Tensor (Data c (pre++Member.nonaxis g k hm hr hp::post))) (q : Tensor (Vec c.parameters))
    (σ : Tensor R0) (y : Space) :
    let rep := Member.nonaxis g k hm hr hp
    let v := memberData c pre rep post w
    let env := Tuple.cons v (.cons q (.cons σ (.cons (ShiftEnclosure.vectorTensor y) .nil)))
    (prepare (layout c g)).eval env =
      .cons v (.cons (fun _ => chartCoord (shapeParams c (pre++rep::post) w) y)
        (.cons (fun _ => heightRatio y) (.cons (ShiftEnclosure.vectorTensor y)
          (.cons (fun _ => ‖y‖) (.cons (fun _ => ‖y‖^2) (.cons q (.cons σ .nil))))))) := by
  intro rep v env
  exact prepare_space (layout c g) v q σ y _ (memberChartLength c pre rep post w)

/-- The axisymmetric branch passes the same chart length through its prefix
before evaluating the stream and swirl. -/
theorem prepare_axis_member (c : Chart) (pre post : List Member) (g : MeshLayout)
    (high : ℕ) (l j : ℤ) (ht : 2 ≤ g.radialT.order) (hx : 2 ≤ g.radialX.order)
    (w : Tensor (Data c (pre++Member.axis g high l j ht hx::post))) (q : Tensor (Vec c.parameters))
    (σ : Tensor R0) (y : Space) :
    let rep := Member.axis g high l j ht hx
    let s := layout c g
    let v := block (memberData c pre rep post w) 0 (ProfileKey.Data s).shape.head!
    let env := Tuple.cons v (.cons q (.cons σ (.cons (ShiftEnclosure.vectorTensor y) .nil)))
    (prepare s).eval env =
      .cons v (.cons (fun _ => chartCoord (shapeParams c (pre++rep::post) w) y)
        (.cons (fun _ => heightRatio y) (.cons (ShiftEnclosure.vectorTensor y)
          (.cons (fun _ => ‖y‖) (.cons (fun _ => ‖y‖^2) (.cons q (.cons σ .nil))))))) := by
  intro rep s v env
  let u := memberData c pre rep post w
  let m := (ProfileKey.Data s).shape.head!
  have hm : 0 < m := by change 0 < (((1+_+_)+2+_)+_)+_; omega
  have size : 0+m ≤ rep.localSize c := by change 0+m ≤ m+3+(c.originDegree+1); omega
  have read : vectorEntry v 0 = vectorEntry u 0 := by
    exact (entry_fin v ⟨0,hm⟩).trans (ShiftEnclosure.slice_packedEntry
      (.here : Slot [rep.localData c] _) (.cons u .nil) 0 size ⟨0,hm⟩)
  exact prepare_space s v q σ y _ (read.trans (memberChartLength c pre rep post w))

/-- At a physical point, the inverse chart recovers its Euclidean radius. -/
theorem chartRadius_at_point (P : ShapeParams) (pos : 0 < P.chartLength) (y : Space) :
    chartRadius P (chartCoord P y) = ‖y‖ := by
  let r := ‖y‖
  have den : r + P.chartLength ≠ 0 := (add_pos_of_nonneg_of_pos (norm_nonneg y) pos).ne'
  have gap : 1-r/(r+P.chartLength) = P.chartLength/(r+P.chartLength) := by
    field_simp [den] <;> ring
  change P.chartLength * (r/(r+P.chartLength)) / (1-r/(r+P.chartLength)) = r
  rw [gap]
  field_simp [den,pos.ne'] <;> ring

/-- The scaled slope actually passed to a nonaxisymmetric key equals the
paper's phase slope at that physical point, including the origin. -/
theorem nonaxis_physical_slope (c : Chart) (pre post : List Member) (g : MeshLayout) (k : Key)
    (hm : k.azimuth ≠ 0) (hr : 2 ≤ g.radialT.order) (hp : 2 ≤ g.polarX.order)
    (w : (certificate c (pre++Member.nonaxis g k hm hr hp::post)).witness)
    (q : Tensor (Vec c.parameters)) (σ : Tensor R0) (y : Space) (o : Coord []) :
    let rep := Member.nonaxis g k hm hr hp
    let rs := pre++rep::post
    let P := shapeParams c rs w.val
    let v := memberData c pre rep post w.val
    let env := Tuple.cons v (.cons q (.cons σ (.cons (ShiftEnclosure.vectorTensor y) .nil)))
    ((basePhase (layout c g) k).eval ((prepare (layout c g)).eval env)).get (.next .here) o =
      phaseSlope P (chartCoord P y) := by
  intro rep rs P v env
  have chart := prepare_nonaxis_member c pre post g k hm hr hp w.val q σ y
  refine (congrArg (fun inputs : Tuple Tensor (Prepared (layout c g)) =>
    ((basePhase (layout c g) k).eval inputs).get (.next .here) o) chart).trans ?_
  have h := nonaxis_phase c pre post g k hm hr hp w (fun _ => chartCoord P y) (fun _ => heightRatio y)
    (ShiftEnclosure.vectorTensor y) (fun _ => ‖y‖) (‖y‖^2) (sq_nonneg _) q σ o
  rw [phaseSlope,chartRadius_at_point P (shapeParams_valid c rs w).chartLength_pos]
  exact h.2.1

end
end AlpogeBuckmaster.Translation.ProfileField
