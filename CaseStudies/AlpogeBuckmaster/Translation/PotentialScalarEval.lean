import Certificate.PotentialScalarEval
import Translation.PotentialCylEval
import Translation.PotentialSeries
import Translation.ProfileChart

namespace AlpogeBuckmaster.Translation.PotentialEvaluation
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio weightPoly)
open ProfileField
open ShiftEnclosure (vectorTensor packedEntry readAt_eval normSq_eval)
open private scalar_sum from Translation.PotentialCoordinates
open private tuple_one scalar_one from Translation.PotentialCylEval
open private entry_fin from Translation.ProfileChart
open private paperKey packedKey component from Translation.PotentialSeries
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

set_option maxHeartbeats 750000

def scalarParams (c : PotentialEntry.ChartLayout P) (w : Tensor P) : ShapeParams :=
  shapeParams c.chart [] (PotentialEntry.read c.data w)

private theorem length_entry (c : Chart) (w : Tensor (Data c [])) :
    (shapeParams c [] w).chartLength = packedEntry w 0 0 := by
  let sw := stepData c [] w
  let n := (StepPhase.Data c.stepCells c.stepDegree).shape.head!
  have hs : 0 < n := by change 0 < 1+_+_; omega
  have hw : 0 < (Data c []).shape.head! := by
    change 0 < ((n+2+c.parameters)+(c.originDegree+2))+_; omega
  have length : (shapeParams c [] w).chartLength = vectorEntry sw 0 := sum_delta_vector sw 0
  rw [length]
  exact (entry_fin sw ⟨0,hs⟩).trans ((stepData_entry c [] w ⟨0,hs⟩ ⟨0,hw⟩ rfl).trans
    (by
      change w (vecCoord ⟨0,hw⟩) = (if h : 0 < (Data c []).shape.head! then w (vecCoord ⟨0,h⟩) else 0)
      rw [dite_eq_left hw]))

private theorem columns_eval (c : PotentialEntry.ChartLayout P) (w : Tensor P) :
    let v := PotentialEntry.read c.data w
    let p := (StepPhase.Data c.chart.stepCells c.chart.stepDegree).shape.head!
    (chartColumns c).eval (.cons w .nil) = .cons (fun _ => (scalarParams c w).chartLength)
      (.cons (fun _ => packedEntry v 0 p) (.cons (fun _ => packedEntry v 0 (p+1)) .nil)) := by
  intro v p
  simp only [chartColumns, TensorMap.pipeMaps_eval]
  rw [tuple_one (c.data.eval _)]
  let args : Tuple Tensor [Data c.chart []] := .cons v .nil
  let L := (ShiftEnclosure.readAt (.here : Slot [Data c.chart []] _) 0).eval args
  let A := (ShiftEnclosure.readAt (.next .here : Slot [R0,Data c.chart []] _) p).eval (.cons L args)
  let B := (ShiftEnclosure.readAt (.next (.next .here) : Slot [R0,R0,Data c.chart []] _) (p+1)).eval
    (.cons A (.cons L args))
  change Tuple.cons (F := Tensor) L (.cons A (.cons B .nil)) = _
  have l : L = fun _ => (scalarParams c w).chartLength := by
    funext u
    exact (readAt_eval (.here : Slot [Data c.chart []] _) 0 args u).trans (length_entry c.chart v).symm
  have a : A = fun _ => packedEntry v 0 p := by
    funext u
    exact readAt_eval (.next .here : Slot [R0,Data c.chart []] _) p (.cons L args) u
  have b : B = fun _ => packedEntry v 0 (p+1) := by
    funext u
    exact readAt_eval (.next (.next .here) : Slot [R0,R0,Data c.chart []] _) (p+1) (.cons A (.cons L args)) u
  rw [l, a, b]

def radialArgs (w : Tensor P) (A : ShapeParams) (σ : ℝ) (y : Space) : Tuple Tensor (RadialPrepared P) :=
  .cons w (.cons (fun _ => chartCoord A y) (.cons (fun _ => heightRatio y)
    (.cons (fun _ => realCis (pointAngle y)) (.cons (fun _ => σ)
      (.cons (fun _ => A.radialPhase (‖y‖^2)) .nil)))))

/-- The compactifying radial chart, the polar ratio, and the radial phase
all read the same physical position and the same decoded chart header. -/
theorem radialPrepared_eval (c : PotentialEntry.ChartLayout P) (w : Tensor P) (σ : ℝ) (y : Space) :
    (radialPrepared c).eval (sample w σ y) = radialArgs w (scalarParams c w) σ y := by
  let P' := scalarParams c w
  let env := sample w σ y
  let sq := (ShiftEnclosure.normSq (.next (.next .here) : Slot (Query P) _)).eval env
  have hs : sq = fun _ => ‖y‖^2 :=
    funext (normSq_eval _ env y (fun _ => rfl))
  simp only [radialPrepared, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, prepare_eval]
  change (radialGeometry P).eval ((prepared w σ y).append
    ((.cons sq .nil : Tuple Tensor [R0]).append ((chartColumns c).eval (.cons w .nil)))) = radialArgs w P' σ y
  rw [columns_eval c w]
  let v := PotentialEntry.read c.data w
  let j := (StepPhase.Data c.chart.stepCells c.chart.stepDegree).shape.head!
  let A := packedEntry v 0 j
  let B := packedEntry v 0 (j+1)
  let rad := ∑ u : Coord [], Real.sqrt (sq u)
  change Tuple.cons (F := Tensor) w
    (.cons (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], rad/(rad+P'.chartLength))
      (.cons (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], y 2/rad)
        (.cons (a := C0) (fun _ => realCis (pointAngle y))
          (.cons (a := R0) (fun _ => σ)
            (.cons (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ u : Coord [],
              A * Real.log (1+sq u/B)) .nil))))) = _
  have rr : rad = ‖y‖ := by simp [rad,hs,scalar_sum, Real.sqrt_sq (norm_nonneg _)]
  rw [rr, hs]
  simp only [scalar_sum, radialArgs, chartCoord, heightRatio] <;> rfl

private theorem scalePotential_eval (lo hi ax : ℕ) (sine : Bool) (κ : ℤ)
    (amp χ : ℂ) (t x p : ℝ) (o : Coord []) :
    ((scalePotential lo hi ax sine κ).eval (.cons (fun _ => amp) (.cons (fun _ => χ)
      (.cons (fun _ => t) (.cons (fun _ => x) (.cons (fun _ => p) .nil)))))).get .here o =
      χ * realCis ((κ : ℝ)*p) * weightPoly lo hi t *
        (((1-x^2)^ax * (if sine then Real.sqrt (1-x^2) else 1) : ℝ) : ℂ) * amp := by
  cases sine <;> simp only [scalePotential, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true]
  · change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      χ * realCis (↑κ*p) * weightPoly lo hi t * (((1-x^2)^ax * 1 : ℝ) : ℂ) * amp) = _
    simp [scalar_sum]
  · change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      χ * realCis (↑κ*p) * weightPoly lo hi t * (((1-x^2)^ax * Real.sqrt (1-x^2) : ℝ) : ℂ) * amp) = _
    simp [scalar_sum]

/-- The finite scalar evaluator agrees with the paper's weighted potential
term throughout the physical chart. The sorted axes come from its scalar
coefficient certificate. -/
theorem scalarPotential_eval (s : PotentialSeries.ScalarLayout P) (A : ShapeParams) (κ : FieldKey)
    (angle : ℤ) (sine : Bool) (w : Tensor P) (σ : ℝ) (y : Space) (o : Coord [])
    (hp : 0 < s.t.cells) (hq : 0 < s.x.cells)
    (radial : (s.t.decode (PotentialEntry.read s.jet w) 0).breaks.Pairwise (· < ·))
    (height : (s.x.decode (PotentialEntry.read s.jet w) (s.t.cells+1)).breaks.Pairwise (· < ·)) :
    ((scalarPotential s (labelTime κ.label) angle κ.phaseIndex sine).eval
      (radialArgs w A σ y)).get .here o =
      PotentialShape.scalarValue A κ angle sine (s.decode w) σ y := by
  let t := chartCoord A y
  let x := heightRatio y
  let p := A.radialPhase (‖y‖^2)
  let φ := pointAngle y
  let C := Complex.exp (↑(2*Real.pi*(labelTime κ.label : ℝ)*σ + (angle : ℝ)*φ)*Complex.I)
  let U := (s.decode w).amp.toSpline.evalHalf t x
  let env := radialArgs w A σ y
  have amp : (radialSpline s 0 0).eval env = .cons (fun _ => U) .nil := by
    apply scalar_one
    intro u
    simp only [radialSpline, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    change ((JetSpline.selectedDerivative s.t s.x 0 0).eval
      ((s.jet.eval (.cons w .nil)).append (.cons (a := R0) (fun _ => t)
        (.cons (a := R0) (fun _ => x) .nil)))).get .here u = _
    rw [tuple_one (s.jet.eval _)]
    have hu : u = fun j => Fin.elim0 j := funext fun j => Fin.elim0 j
    rw [hu]
    exact JetSpline.selectedDerivative_eval s.t s.x 0 0 (PotentialEntry.read s.jet w) t x hp hq radial height
  have char : ((character (labelTime κ.label) angle).eval
      (.cons (fun _ => realCis φ) (.cons (fun _ => σ) .nil))) = .cons (fun _ => C) .nil := by
    apply scalar_one
    exact character_eval (labelTime κ.label) angle σ φ
  simp only [scalarPotential, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change ((scalePotential s.lowOrder s.highOrder s.axisPower sine κ.phaseIndex).eval
    ((((radialSpline s 0 0).eval env).append
      ((character (labelTime κ.label) angle).eval (.cons (fun _ => realCis φ) (.cons (fun _ => σ) .nil)))).append
      (.cons (a := R0) (fun _ => t) (.cons (a := R0) (fun _ => x)
        (.cons (a := R0) (fun _ => p) .nil))))).get .here o = _
  rw [amp, char]
  change ((scalePotential s.lowOrder s.highOrder s.axisPower sine κ.phaseIndex).eval
    (.cons (fun _ => U) (.cons (fun _ => C) (.cons (fun _ => t) (.cons (fun _ => x)
      (.cons (fun _ => p) .nil)))))).get .here o = _
  rw [scalePotential_eval, realCis_eq]
  unfold PotentialShape.scalarValue
  dsimp only [PotentialSeries.ScalarLayout.decode]
  have hphase :
      C * Complex.exp (↑((κ.phaseIndex : ℝ)*p)*Complex.I) =
        Complex.exp (↑(2*Real.pi*(labelTime κ.label:ℝ)*σ + (angle:ℝ)*φ +
          (κ.phaseIndex:ℝ)*p)*Complex.I) := by
    dsimp only [C]
    rw [← Complex.exp_add, Complex.ofReal_add, add_mul]
    push_cast
    congr 1
    ring
  rw [hphase]
  rfl

private theorem vecCoord_fst (i : Fin 3) (b : Fin [3].length) : (vecCoord i b).val = i.val := by
  have hb : b = ⟨0, by decide⟩ := by
    apply Fin.ext
    have h : b.val < 1 := b.isLt
    change b.val = 0
    omega
  exact hb ▸ rfl

private theorem realComponents_eval (p n z : ℂ) (i : Fin 3) :
    (realComponents.eval (.cons (fun _ => p) (.cons (fun _ => n) (.cons (fun _ => z) .nil)))).get
      .here (vecCoord i) = (PotentialShape.coordsOfComponents p n z i).re := by
  fin_cases i <;>
    simp only [realComponents, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot, TensorMap.eval,
      Step.eval, sumPositions, selectTensors, indexEq, Expr.fromInteger, Tuple.get]
  all_goals
    dsimp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HMul.hMul, Mul.mul, HDiv.hDiv, Div.div,
      OfNat.ofNat, Expr.eval, lookup]
    norm_num [Expr.eval, lookup, Tuple.get, Coord, vecCoord_fst, Int.sub, PotentialShape.coordsOfComponents,
      Complex.div_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
  · change (1*(p.re+n.re))/2 + (0*(p.im-n.im))/2 + 0*z.re = _
    ring
  · change (0*(p.re+n.re))/2 + (1*(p.im-n.im))/2 + 0*z.re = _
    ring
  · change (0*(p.re+n.re))/2 + (0*(p.im-n.im))/2 + 1*z.re = _
    ring

private theorem term_eval (c : PotentialEntry.ChartLayout P) (parts : PotentialSeries.Component → PotentialSeries.ScalarLayout P)
    (κ : PotentialSeries.Key) (w : Tensor P) (σ : ℝ) (y : Space) (i : Fin 3)
    (valid : ∀ b, IsJetAxis ((parts b).decode w).amp.tAxis 0 1 ∧
      IsJetAxis ((parts b).decode w).amp.xAxis (-1) 1) :
    ((potentialTerm parts κ).eval (radialArgs w (scalarParams c w) σ y)).get .here (vecCoord i) =
      (PotentialShape.coordsOfComponents
        (PotentialShape.componentValue (scalarParams c w) (paperKey κ) (fun b => (parts (component b)).decode w) .plus σ y)
        (PotentialShape.componentValue (scalarParams c w) (paperKey κ) (fun b => (parts (component b)).decode w) .minus σ y)
        (PotentialShape.componentValue (scalarParams c w) (paperKey κ) (fun b => (parts (component b)).decode w) .axial σ y)
        i).re := by
  let A := scalarParams c w
  let R := radialArgs w A σ y
  let fc (b : PotentialShape.PotComponent) :=
    PotentialShape.componentValue A (paperKey κ) (fun d => (parts (component d)).decode w) b σ y
  have each (b : PotentialShape.PotComponent) :
      ((scalarPotential (parts (component b)) (labelTime (paperKey κ).label)
        (labelAzimuth A.azimuthOrder (paperKey κ).label + b.shift) (paperKey κ).phaseIndex b.carriesSine).eval R)
      = .cons (fun _ => fc b) .nil := by
    let s := parts (component b)
    let data := PotentialEntry.read s.jet w
    have hg := valid (component b)
    obtain ⟨p,_,_,_⟩ := JetSpline.selected_cell s.t data 0 0 1 0 hg.1 zero_lt_one ⟨le_rfl,zero_le_one⟩
    obtain ⟨q,_,_,_⟩ := JetSpline.selected_cell s.x data (s.t.cells+1) (-1) 1 0 hg.2 (by norm_num) (by constructor <;> norm_num)
    apply scalar_one
    intro o
    exact scalarPotential_eval s A (paperKey κ) _ _ w σ y o (Nat.zero_lt_of_lt p.isLt)
      (Nat.zero_lt_of_lt q.isLt) hg.1.sorted hg.2.sorted
  let value (b : PotentialShape.PotComponent) :=
    (scalarPotential (parts (component b)) (labelTime (paperKey κ).label)
      (labelAzimuth A.azimuthOrder (paperKey κ).label + b.shift) (paperKey κ).phaseIndex b.carriesSine).eval R
  simp only [potentialTerm, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (realComponents.eval (((value .plus).append (value .minus)).append (value .axial))).get .here (vecCoord i) = _
  have plus : value .plus = .cons (fun _ => fc .plus) .nil := each .plus
  have minus : value .minus = .cons (fun _ => fc .minus) .nil := each .minus
  have axis : value .axial = .cons (fun _ => fc .axial) .nil := each .axial
  rw [plus, minus, axis]
  exact realComponents_eval _ _ _ i

/-- The Cartesian vector reconstructed from all finite plus/minus/axial
modes agrees with the paper's vector-potential decoder. -/
theorem vectorPotential_eval (c : PotentialEntry.ChartLayout P) (s : PotentialSeries.Layout P)
    (pick : PotentialSeries.KeyLayout P → PotentialSeries.Component → PotentialSeries.ScalarLayout P)
    (readPick : PotentialShape.PotKeyData → PotentialShape.PotComponent → PotentialShape.PotScalar)
    (w : Tensor P) (σ : ℝ) (y : Space) (i : Fin 3)
    (same : ∀ κ ∈ s.keys.toFinset, ∀ b,
      (pick (s.data κ) (component b)).decode w = readPick ((PotentialSeries.decode s w).data (paperKey κ)) b)
    (valid : ∀ κ ∈ s.keys.toFinset, ∀ b, IsJetAxis ((pick (s.data κ) b).decode w).amp.tAxis 0 1 ∧
      IsJetAxis ((pick (s.data κ) b).decode w).amp.xAxis (-1) 1) :
    ((vectorPotential c s pick).eval (sample w σ y)).get .here (vecCoord i) =
      PotentialShape.vectorPotential (scalarParams c w) (PotentialSeries.decode s w) readPick σ y i := by
  let A := scalarParams c w
  let S := PotentialSeries.decode s w
  let f (κ : FieldKey) :=
    PotentialShape.coordsOfComponents
      (PotentialShape.componentValue A κ (readPick (S.data κ)) .plus σ y)
      (PotentialShape.componentValue A κ (readPick (S.data κ)) .minus σ y)
      (PotentialShape.componentValue A κ (readPick (S.data κ)) .axial σ y) i
  rw [vectorPotential, TensorMap.pipeMaps_eval, radialPrepared_eval, sumVectors_eval, Finset.sum_map_toList]
  have hkeys : S.keys = s.keys.toFinset.image paperKey := by
    ext κ
    change κ ∈ (s.keys.map paperKey).toFinset ↔ _
    simp [Finset.mem_image, List.mem_map]
  unfold PotentialShape.vectorPotential
  have coord (z : Fin 3 → ℂ) : realPartVec z i = (z i).re := rfl
  simp only [coord, Finset.sum_apply]
  change _ = (∑ κ ∈ S.keys, f κ).re
  have injective : Function.Injective paperKey := fun a b e => show a = b from congrArg packedKey e
  rw [hkeys, Finset.sum_image injective.injOn]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro κ hκ
  rw [term_eval c (pick (s.data κ)) κ w σ y i (valid κ hκ)]
  simp only [same κ hκ, f]
  rfl

private theorem paper_key_mem (s : PotentialSeries.Layout P) (v : Tensor P)
    (κ : PotentialSeries.Key) (hk : κ ∈ s.keys.toFinset) : paperKey κ ∈ (PotentialSeries.decode s v).keys :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨κ, List.mem_toFinset.mp hk, rfl⟩)

theorem theta_eval (c : PotentialEntry.ChartLayout P) (s : PotentialSeries.Layout P)
    (w : (PotentialSeries.certificate s).witness) (σ : ℝ) (y : Space) (i : Fin 3) :
    ((vectorPotential c s PotentialSeries.KeyLayout.theta).eval (sample w.val σ y)).get .here (vecCoord i) =
      ((PotentialSeries.decode s w.val).toPotentialData (scalarParams c w.val)).theta σ y i := by
  apply vectorPotential_eval c s PotentialSeries.KeyLayout.theta PotentialShape.PotKeyData.theta w.val σ y i
  · intro κ _ b
    rfl
  · intro κ hκ b
    have h := (PotentialSeries.valid s w).theta_scalar _ (paper_key_mem s w.val κ hκ)
    cases b with
    | plus => exact ⟨(h .plus).smooth_class.t_axis, (h .plus).smooth_class.x_axis⟩
    | minus => exact ⟨(h .minus).smooth_class.t_axis, (h .minus).smooth_class.x_axis⟩
    | axial => exact ⟨(h .axial).smooth_class.t_axis, (h .axial).smooth_class.x_axis⟩

theorem phi_eval (c : PotentialEntry.ChartLayout P) (s : PotentialSeries.Layout P)
    (w : (PotentialSeries.certificate s).witness) (σ : ℝ) (y : Space) (i : Fin 3) :
    ((vectorPotential c s PotentialSeries.KeyLayout.phi).eval (sample w.val σ y)).get .here (vecCoord i) =
      ((PotentialSeries.decode s w.val).toPotentialData (scalarParams c w.val)).phi σ y i := by
  apply vectorPotential_eval c s PotentialSeries.KeyLayout.phi PotentialShape.PotKeyData.phi w.val σ y i
  · intro κ _ b
    rfl
  · intro κ hκ b
    have h := (PotentialSeries.valid s w).phi_scalar _ (paper_key_mem s w.val κ hκ)
    cases b with
    | plus => exact ⟨(h .plus).smooth_class.t_axis, (h .plus).smooth_class.x_axis⟩
    | minus => exact ⟨(h .minus).smooth_class.t_axis, (h .minus).smooth_class.x_axis⟩
    | axial => exact ⟨(h .axial).smooth_class.t_axis, (h .axial).smooth_class.x_axis⟩

end
end AlpogeBuckmaster.Translation.PotentialEvaluation
