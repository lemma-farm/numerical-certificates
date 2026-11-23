import Certificate.PressureKey
import Translation.MemberFirstJet
import Translation.MovedKeyPhase

namespace AlpogeBuckmaster.Translation.PressureKey
open NumericalCertificates RealNode
open Breakdown Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (heightRatio weightPoly cellIndex cellCount atFirst)
open ProfileKey (C0 C3 Layout Prepared prepare block)
open ShiftEnclosure (packedEntry vectorTensor)
open private Key.phaseKey phaseLayout phaseMap pressureParts contract from Certificate.PressureKey
open private movedPhase_prepared from Translation.MovedKeyPhase
noncomputable section

attribute [local irreducible] JetSpline.firstJet prepare

def Key.paperKey (k : Key) : FieldKey :=
  ⟨(k.azimuth,k.timeLabel),k.phaseIndex⟩

/-- The pressure amplitude is decoded from its own spline block. -/
def decode (t x : JetSpline.Axis) (k : Key) (a : Tensor (JetSpline.Data t x)) : PressureKeyAmp :=
  ⟨(JetSpline.decode t x a).toSpline,k.lowOrder,k.highOrder,k.axisOrder⟩

private theorem contract_eval (k : Key) (jet : Tensor C3) (z : ℂ) (d t x : ℝ) (o : Coord []) :
    ((contract k).eval (.cons jet (.cons (fun _ => z) (.cons (fun _ => d) (.cons (fun _ => t)
      (.cons (fun _ => x) .nil)))))).get .here o =
      z * (weightPoly k.lowOrder k.highOrder t * (((1-x^2)^k.axisOrder : ℝ) : ℂ) * jet (vecCoord 0)) := by
  let gate (j : Coord [3]) : ℝ := ((if ((j 0).val : ℤ)-0=0 then 1 else 0 : ℤ) : ℝ)
  change (∑ j : Coord [3], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    z * ((gate j * t^k.lowOrder*(1-t)^k.highOrder*(1-x^2)^k.axisOrder : ℝ) : ℂ) * jet j) = _
  rw [sumVector,Fin.sum_univ_three]
  norm_num [gate,vecCoord,Coord,weightPoly]
  ring

private theorem pressure_on_axis (P : ShapeParams) (k : Key) (A : PressureKeyAmp)
    (σ : ℝ) (y : Space) (h0 : y 0 = 0) (h1 : y 1 = 0) (hAxis : 1 ≤ A.axisOrder)
    (hOrigin : 1 ≤ A.lowOrder ∨ A.amp.evalHalf 0 0 = 0) :
    pressureKeyValue P k.paperKey A σ y = 0 := by
  have normY : ‖y‖ = |y 2| := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
    simp [h0,h1,Real.sqrt_sq_eq_abs]
  by_cases h2 : y 2 = 0
  · have t0 : chartCoord P y = 0 := by simp [chartCoord,normY,h2]
    have x0 : heightRatio y = 0 := by simp [heightRatio,normY,h2]
    rcases hOrigin with low | vanishes
    · simp [pressureKeyValue,t0,x0,weightPoly,show A.lowOrder ≠ 0 by omega]
    · simp [pressureKeyValue,t0,x0,vanishes]
  · have hx : heightRatio y ^ 2 = 1 := by
      rw [heightRatio,normY,div_pow,sq_abs,div_self (pow_ne_zero _ h2)]
    simp [pressureKeyValue,hx,show A.axisOrder ≠ 0 by omega]

private theorem header_entry (c : ProfileField.Chart) (t x : JetSpline.Axis) (ht hx)
    (rs : List ProfileField.Member) (w : Tensor (ProfileField.Data c rs))
    (i : ℕ) (hi : i < ProfileField.header c) :
    let s := phaseLayout c t x ht hx
    let v : Tensor (ProfileKey.Data s) := block w 0 (ProfileKey.Data s).shape.head!
    packedEntry v 0 i = packedEntry w 0 i := by
  intro s v
  have fit : i < ProfileKey.polar s + (JetSpline.Data s.polarT s.polarX).shape.head! := by
    change i < ProfileField.header c + _ + _
    omega
  have read : v (vecCoord ⟨i,fit⟩) = vectorEntry w i := by
    change (∑ j : Coord [ProfileField.common c + (rs.map ProfileField.Member.width).sum],
      ((if ((j 0).val : ℤ)-(0+(i : ℤ))=0 then 1 else 0 : ℤ) : ℝ)*w j) = _
    rw [zero_add]
    exact sum_delta_vector w i
  rw [packedEntry,Nat.zero_add,dite_eq_left fit]
  simpa only [packedEntry,vectorEntry,Nat.zero_add] using read

private theorem header_length (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : Tensor (ProfileField.Data c rs)) :
    packedEntry w 0 0 = (ProfileField.shapeParams c rs w).chartLength := by
  let sw := ProfileField.stepData c rs w
  have hs : 0 < 1 + (c.stepCells + 3) + (c.stepCells + 2) * (c.stepDegree + 1) := by omega
  have hw : 0 < (ProfileField.Data c rs).shape.head! := by
    change 0 < ((1 + _ + _) + 2 + _) + (_ + 2) + _
    omega
  calc
    packedEntry w 0 0 = w (vecCoord ⟨0,hw⟩) := dite_eq_left hw
    _ = sw (vecCoord ⟨0,hs⟩) := (ProfileField.stepData_entry c rs w ⟨0,hs⟩ ⟨0,hw⟩ rfl).symm
    _ = vectorEntry sw 0 := by
      unfold vectorEntry
      rw [dite_eq_left hs]
    _ = (ProfileField.shapeParams c rs w).chartLength := (sum_delta_vector sw 0).symm

private theorem pressureParts_eval (s : Layout) (a b : JetSpline.Axis) (ha hb)
    (phase : TensorMap (Prepared s) [C0,R0])
    (data : Tensor (JetSpline.Data a b)) (w : Tensor (ProfileKey.Data s))
    (t x : Tensor R0) (y : Tensor (Vec 3)) (r sq : Tensor R0)
    (q : Tensor (Vec s.parameters)) (σ : Tensor R0) (z : Tensor C0) (d : Tensor R0)
    (h : phase.eval (.cons w (.cons t (.cons x (.cons y
      (.cons r (.cons sq (.cons q (.cons σ .nil)))))))) = .cons z (.cons d .nil)) :
    let env : Tuple Tensor (JetSpline.Data a b :: Prepared s) := .cons data (.cons w (.cons t
      (.cons x (.cons y (.cons r (.cons sq (.cons q (.cons σ .nil))))))))
    let jet := ((JetSpline.firstJet a b ha hb).eval (.cons data (.cons t (.cons x .nil)))).get .here
    (pressureParts s a b ha hb phase).eval env =
      .cons jet (.cons z (.cons d (.cons t (.cons x .nil)))) := by
  intro env jet
  let jetEnv : Tuple Tensor [JetSpline.Data a b,R0,R0] := .cons data (.cons t (.cons x .nil))
  let prepared : Tuple Tensor (Prepared s) := .cons w (.cons t (.cons x (.cons y
    (.cons r (.cons sq (.cons q (.cons σ .nil)))))))
  let coords : Tuple Tensor [R0,R0] := .cons t (.cons x .nil)
  change phase.eval prepared = _ at h
  have reduce (j : TensorMap (JetSpline.Data a b :: Prepared s) [JetSpline.Data a b,R0,R0])
      (p : TensorMap (JetSpline.Data a b :: Prepared s) (Prepared s))
      (c : TensorMap (JetSpline.Data a b :: Prepared s) [R0,R0])
      (hj : j.eval env = jetEnv) (hp : p.eval env = prepared) (hc : c.eval env = coords) :
      ((TensorMap.pairMaps (TensorMap.pipeMaps j (JetSpline.firstJet a b ha hb))
        (TensorMap.pairMaps (TensorMap.pipeMaps p phase) c)).eval env) =
        .cons jet (.cons z (.cons d (.cons t (.cons x .nil)))) := by
    rw [TensorMap.pairMaps_eval,TensorMap.pairMaps_eval,
      TensorMap.pipeMaps_eval (f := j), TensorMap.pipeMaps_eval (f := p), hj,hp,h,hc]
    have singleton (out : Tuple Tensor [C3]) : out = .cons (out.get .here) .nil := by
      cases out with | cons a tail => cases tail; rfl
    exact congrArg (fun out : Tuple Tensor [C3] => out.append
      (.cons z (.cons d (.cons t (.cons x .nil))))) (singleton _)
  unfold pressureParts
  exact reduce _ _ _ rfl rfl rfl

private theorem first_cell {knots : List ℝ} (ordered : knots.Pairwise (· < ·))
    (first : knots.head? = some 0) : cellIndex knots 0 = 0 := by
  cases knots with
  | nil => rfl
  | cons l ls =>
    have h : l = 0 := Option.some.inj first
    subst l
    unfold cellIndex
    have no : ls.dropLast.filter (fun b => decide (b ≤ 0)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have hd := (List.pairwise_cons.mp ordered).1 b ((List.dropLast_sublist ls).subset hb)
      simpa using not_le.mpr hd
    change (ls.dropLast.filter _).length = 0
    rw [no]
    rfl

private theorem origin_eval (a b : JetSpline.Axis) (k : Key) (amp : (JetSpline.mesh a b).witness)
    (h : ∀ j < cellCount (decode a b k amp.val).amp.mesh.xBreaks,
      atFirst 0 ((decode a b k amp.val).amp.piece 0 j) = 0) :
    (decode a b k amp.val).amp.evalHalf 0 0 = 0 := by
  let S := (decode a b k amp.val).amp
  obtain ⟨ta,xa⟩ := JetSpline.decoded_axes a b amp
  obtain ⟨j,hj,_,_⟩ := JetSpline.selected_cell b amp.val (a.cells+1) (-1) 1 0 xa
    (by norm_num) (by constructor <;> norm_num)
  have hi : cellIndex S.mesh.tBreaks 0 = 0 := first_cell ta.sorted ta.first
  have hx : cellIndex S.mesh.xBreaks 0 = j.val := hj
  have count : cellCount S.mesh.xBreaks = b.cells := by
    change cellCount (List.ofFn _) = b.cells
    simp [cellCount]
  have bound : j.val < cellCount S.mesh.xBreaks := count.symm ▸ j.isLt
  have trace : atFirst 0 (S.piece 0 j.val) = 0 := h j.val bound
  have eval_trace (f : MvPolynomial (Fin 2) ℂ) :
      MvPolynomial.eval ![(0 : ℂ),0] (atFirst 0 f) = MvPolynomial.eval ![(0 : ℂ),0] f := by
    change MvPolynomial.aeval ![(0 : ℂ),0] (MvPolynomial.bind₁ _ f) =
      MvPolynomial.aeval ![(0 : ℂ),0] f
    rw [MvPolynomial.aeval_bind₁]
    have args : (fun i : Fin 2 => MvPolynomial.aeval ![(0 : ℂ),0]
        (if i = 0 then MvPolynomial.C (0 : ℂ) else MvPolynomial.X 1)) = ![0,0] := by
      funext i
      fin_cases i <;> simp
    exact congrArg (fun g : Fin 2 → ℂ => MvPolynomial.aeval g f) args
  change MvPolynomial.eval ![(0 : ℂ),0] (S.piece (cellIndex S.mesh.tBreaks 0)
    (cellIndex S.mesh.xBreaks 0)) = 0
  rw [hi,hx,← eval_trace,trace,map_zero]

/-- A pressure representative uses the field's chart and moved phase and an
independently certified scalar spline. The axial vanishing assumptions give
the paper value also where the normalized azimuthal character is zero. -/
theorem evaluate_eq (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) (a b : JetSpline.Axis) (ha hb) (k : Key)
    (amp : (JetSpline.mesh a b).witness)
    (hAxis : k.azimuth ≠ 0 → 1 ≤ k.axisOrder)
    (hOrigin : k.azimuth ≠ 0 → 1 ≤ k.lowOrder ∨
      ∀ j < cellCount (decode a b k amp.val).amp.mesh.xBreaks,
        atFirst 0 ((decode a b k amp.val).amp.piece 0 j) = 0)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (o : Coord []) :
    let P := ProfileField.movedShapeParams c rs w.val q
    let env : Tuple Tensor [ProfileField.Data c rs,JetSpline.Data a b,Vec c.parameters,R0,Vec 3] :=
      .cons w.val (.cons amp.val (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))
    ((evaluate c a b ha hb k).eval env).get .here o =
      pressureKeyValue P k.paperKey (decode a b k amp.val) σ y := by
  intro P env
  let s := phaseLayout c a b ha hb
  let v : Tensor (ProfileKey.Data s) := block w.val 0 (ProfileKey.Data s).shape.head!
  let t := chartCoord P y
  let x := heightRatio y
  let z : ℂ := if (y 0 = 0 ∧ y 1 = 0) ∧ k.azimuth ≠ 0 then 0 else keyPhase P k.paperKey σ y
  let d := (k.phaseIndex : ℝ)*phaseSlope P t
  have head (i : ℕ) (hi : i < ProfileField.header c) : packedEntry v 0 i = packedEntry w.val 0 i :=
    header_entry c a b ha hb rs w.val i hi
  have length : vectorEntry v 0 = P.chartLength :=
    (head 0 (by change 0 < (1 + _ + _) + 2 + _; omega)).trans (header_length c rs w.val)
  have chart : (prepare s).eval (.cons v (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))) =
      .cons v (.cons (fun _ => t) (.cons (fun _ => x) (.cons (vectorTensor y)
        (.cons (fun _ => ‖y‖) (.cons (fun _ => ‖y‖^2) (.cons q (.cons (fun _ => σ) .nil))))))) :=
    ProfileKey.prepare_space s v q (fun _ => σ) y _ length
  have phase := movedPhase_prepared c rs ⟨a,b,a,b,ha,hb,ha,hb⟩ (Key.phaseKey k) w v head q σ y
  have parts := pressureParts_eval s a b ha hb (phaseMap s k) amp.val v (fun _ => t) (fun _ => x)
    (vectorTensor y) (fun _ => ‖y‖) (fun _ => ‖y‖^2) q (fun _ => σ) (fun _ => z) (fun _ => d) phase
  let jet := ((JetSpline.firstJet a b ha hb).eval (.cons amp.val
    (.cons (fun _ => t) (.cons (fun _ => x) .nil)))).get .here
  have chartMem := ProfileField.space_in_chart P (ProfileField.shapeParams_valid c rs w).chartLength_pos y
  have ampEval : jet (vecCoord 0) = (decode a b k amp.val).amp.evalHalf t x :=
    JetSpline.firstJet_evalHalf a b ha hb amp t x chartMem.1 chartMem.2
  unfold evaluate
  rw [TensorMap.pipeMaps_eval,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  change ((contract k).eval ((pressureParts s a b ha hb (phaseMap s k)).eval (.cons amp.val
    ((prepare s).eval (.cons v (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))))))).get .here o = _
  rw [chart,parts,contract_eval k jet z d t x o,ampEval]
  by_cases h : (y 0 = 0 ∧ y 1 = 0) ∧ k.azimuth ≠ 0
  · have vanishes := (hOrigin h.2).imp id (origin_eval a b k amp)
    rw [pressure_on_axis P k _ σ y h.1.1 h.1.2 (hAxis h.2) vanishes]
    simp only [z,ite_eq_left h,zero_mul]
  · simp only [z,ite_eq_right h,pressureKeyValue,decode,t,x]

end
end AlpogeBuckmaster.Translation.PressureKey
