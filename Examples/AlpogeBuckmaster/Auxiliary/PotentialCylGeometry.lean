import Certificate.PotentialCyl
import Translation.JetMesh
import Translation.JetCellSelection

namespace AlpogeBuckmaster.Translation.PotentialCyl

open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
open JetSpline (Axis)
open private endpoint endpointProgram meshGaps endpoints splineChecks from Certificate.PotentialCyl
open private gap_pos from Translation.JetMesh
noncomputable section

def scalar (v : ℝ) : Tensor R0 := fun _ => v

def scalarCoord : Coord [] := fun i => Fin.elim0 i

def splineTests (ε M R : ℝ) : Tuple Tensor [R0, R0, R0] :=
  .cons (scalar ε) (.cons (scalar M) (.cons (scalar R) .nil))

private theorem scalarSum (a : ℝ) : (∑ _ : Coord [], a) = a := by simp [Coord]

private theorem endpoint_eval (w : Slot Γ (Vec n)) (i : ℕ) (sign : ℤ) (v ε : Slot Γ R0)
    (env : Tuple Tensor Γ) (E V : ℝ) (he : env.get ε = scalar E) (hv : env.get v = scalar V)
    (hi : i < n) (o : Coord []) :
    (endpoint w i sign v ε).eval env o = E - |vectorEntry (env.get w) i - (sign : ℝ) * V| := by
  change (∑ a : Coord [n], ∑ b : Coord [], ∑ c : Coord [],
    ((if ((a 0).val : ℤ)-i = 0 then 1 else 0 : ℤ) : ℝ) *
      (env.get ε c-Real.sqrt ((env.get w a-(sign : ℝ)*env.get v b)^2))) = _
  simp only [he, hv, scalar, Real.sqrt_sq_eq_abs, scalarSum]
  exact sum_delta_vector (fun a => E - |env.get w a - (sign : ℝ)*V|) i |>.trans (by
    simp only [vectorEntry, dite_eq_left hi])

private theorem endpointProgram_eval (t x : Axis) (i : ℕ) (sign : ℤ) (support : Bool)
    (v : Tensor (JetSpline.Data t x)) (ε M R : ℝ)
    (hi : i < (JetSpline.Data t x).shape.head!) :
    (endpointProgram t x i sign support).eval (.cons v (splineTests ε M R)) =
      .cons (scalar (ε - |vectorEntry v i - (sign : ℝ) * (if support then R else M)|)) .nil := by
  have fits : i < t.cells+1+(x.cells+1)+2*t.width*x.width := hi
  cases support
  · change Tuple.cons ((endpoint .here i sign (.next (.next .here)) (.next .here)).eval
      (.cons v (splineTests ε M R))) .nil =
      .cons (scalar (ε - |vectorEntry v i - (sign : ℝ) * M|)) .nil
    congr 1
    funext o
    exact endpoint_eval .here i sign (.next (.next .here)) (.next .here)
      (.cons v (splineTests ε M R)) ε M rfl rfl fits o
  · change Tuple.cons ((endpoint .here i sign (.next (.next (.next .here))) (.next .here)).eval
      (.cons v (splineTests ε M R))) .nil =
      .cons (scalar (ε - |vectorEntry v i - (sign : ℝ) * R|)) .nil
    congr 1
    funext o
    exact endpoint_eval .here i sign (.next (.next (.next .here))) (.next .here)
      (.cons v (splineTests ε M R)) ε R rfl rfl fits o

private theorem knot_table (a : Axis) (v : Tensor (Vec n)) (offset : ℕ) (i : Fin (a.cells+1)) :
    (JetSpline.knots a offset (.here : Slot [Vec n] _)).eval (.cons v .nil) (vecCoord i) =
      vectorEntry v (offset+i.val) := by
  change (∑ q : Coord [n],
    ((if ((q 0).val : ℤ) - ((offset : ℤ)+i.val) = 0 then 1 else 0 : ℤ) : ℝ) * v q) = _
  rw [← Nat.cast_add]
  exact sum_delta_vector v _

private theorem axis_of_knots (a : Axis) (v : Tensor (Vec n)) (offset : ℕ) (low high : ℝ)
    (mono : StrictMono fun i : Fin (a.cells+1) => vectorEntry v (offset+i.val))
    (head : vectorEntry v offset = low) (tail : vectorEntry v (offset+a.cells) = high) :
    IsJetAxis (a.decode v offset) low high := by
  let f (i : Fin (a.cells+1)) := vectorEntry v (offset+i.val)
  change IsJetAxis ⟨List.ofFn f, a.depth, a.bubbles⟩ low high
  refine ⟨List.pairwise_ofFn.mpr mono, ?_, ?_, Nat.succ_pos a.order⟩
  · rw [List.ofFn_succ]
    simpa [f] using head
  · rw [List.ofFn_succ_last]
    simpa [f, List.getLast?_append, List.getLast?_singleton, Option.some_or] using tail

/-- Geometry read from the same physical knots used by the complex coefficients. -/
structure Geometry (r : SplineLayout P) (v : Tensor (JetSpline.Data r.t r.x)) (M R : ℝ) : Prop where
  tAxis : IsJetAxis (JetSpline.decode r.t r.x v).tAxis 0 M
  xAxis : IsJetAxis (JetSpline.decode r.t r.x v).xAxis (-M) M
  radialCut : vectorEntry v r.tCut.val = R
  lowerCut : vectorEntry v (r.t.cells+1+r.xLo.val) = -R
  upperCut : vectorEntry v (r.t.cells+1+r.xHi.val) = R

private theorem eq_of_endpoint {a b : ℝ} (h : ∀ ε, 0 < ε → 0 < ε - |a-b|) : a = b := by
  by_contra ne
  have hpos := h |a-b| (abs_pos.mpr (sub_ne_zero.mpr ne))
  exact (lt_irrefl (0 : ℝ)) (by simpa only [sub_self] using hpos)

attribute [local irreducible] Region.Mem in
theorem spline_geometry (r : SplineLayout P) (v : Tensor (JetSpline.Data r.t r.x)) (M R : ℝ)
    (pass : ∀ ε : ℝ, 0 < ε → (splineChecks r).Mem v (splineTests ε M R)) :
    Geometry r v M R := by
  have checked (ε : ℝ) (hε : 0 < ε) := pass ε hε
  simp only [splineChecks, Region.inter_mem] at checked
  let t := r.t
  let x := r.x
  let T := (JetSpline.knots t 0 (.here : Slot [JetSpline.Data t x] _)).eval (.cons v .nil)
  let X := (JetSpline.knots x (t.cells+1) (.here : Slot [JetSpline.Data t x] _)).eval (.cons v .nil)
  have gapTests := (checked 1 zero_lt_one).1
  unfold Region.Mem at gapTests
  have hT : StrictMono fun i : Fin (t.cells+1) => vectorEntry v (0+i.val) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h := gapTests.1 (vecCoord i)
    have g := gap_pos T i h
    simpa only [T, knot_table] using g
  have hX : StrictMono fun i : Fin (x.cells+1) => vectorEntry v (t.cells+1+i.val) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h := gapTests.2.1 (vecCoord i)
    have g := gap_pos X i h
    simpa only [X, knot_table] using g
  have fits (i : ℕ) (hi : i < r.t.cells+1+(r.x.cells+1)) :
      i < (JetSpline.Data r.t r.x).shape.head! := by
    change i < r.t.cells+1+(r.x.cells+1)+2*r.t.width*r.x.width
    omega
  have ft0 := fits 0 (by omega)
  have ft1 := fits r.t.cells (by omega)
  have fx0 := fits (r.t.cells+1) (by omega)
  have fx1 := fits (r.t.cells+1+r.x.cells) (by omega)
  have fts := fits r.tCut.val (by have := r.tCut.isLt; omega)
  have fxl := fits (r.t.cells+1+r.xLo.val) (by have := r.xLo.isLt; omega)
  have fxh := fits (r.t.cells+1+r.xHi.val) (by have := r.xHi.isLt; omega)
  have value (ε : ℝ) (hε : 0 < ε) :
      (0 < ε - |vectorEntry v 0|) ∧
      (0 < ε - |vectorEntry v r.t.cells - M|) ∧
      (0 < ε - |vectorEntry v (r.t.cells+1) - (-M)|) ∧
      (0 < ε - |vectorEntry v (r.t.cells+1+r.x.cells) - M|) ∧
      (0 < ε - |vectorEntry v r.tCut.val - R|) ∧
      (0 < ε - |vectorEntry v (r.t.cells+1+r.xLo.val) - (-R)|) ∧
      (0 < ε - |vectorEntry v (r.t.cells+1+r.xHi.val) - R|) := by
    have ok := (checked ε hε).2.1
    unfold Region.Mem at ok
    simp only [endpoints, TensorMap.pairMaps_eval,
      endpointProgram_eval _ _ _ _ _ v ε M R ft0, endpointProgram_eval _ _ _ _ _ v ε M R ft1,
      endpointProgram_eval _ _ _ _ _ v ε M R fx0, endpointProgram_eval _ _ _ _ _ v ε M R fx1,
      endpointProgram_eval _ _ _ _ _ v ε M R fts, endpointProgram_eval _ _ _ _ _ v ε M R fxl,
      endpointProgram_eval _ _ _ _ _ v ε M R fxh,
      Tuple.append, allPositive, scalar, Bool.false_eq_true, ite_false, ite_true,
      Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_mul, sub_zero] at ok
    exact ⟨ok.1 scalarCoord, ok.2.1 scalarCoord, ok.2.2.1 scalarCoord, ok.2.2.2.1 scalarCoord,
      ok.2.2.2.2.1 scalarCoord, ok.2.2.2.2.2.1 scalarCoord, ok.2.2.2.2.2.2.1 scalarCoord⟩
  refine ⟨axis_of_knots t v 0 0 M hT ?_ ?_, axis_of_knots x v (t.cells+1) (-M) M hX ?_ ?_, ?_, ?_, ?_⟩
  · exact eq_of_endpoint fun ε hε => by simpa only [sub_zero] using (value ε hε).1
  · simpa only [Nat.zero_add] using eq_of_endpoint fun ε hε => (value ε hε).2.1
  · exact eq_of_endpoint fun ε hε => (value ε hε).2.2.1
  · exact eq_of_endpoint fun ε hε => (value ε hε).2.2.2.1
  · exact eq_of_endpoint fun ε hε => (value ε hε).2.2.2.2.1
  · exact eq_of_endpoint fun ε hε => (value ε hε).2.2.2.2.2.1
  · exact eq_of_endpoint fun ε hε => (value ε hε).2.2.2.2.2.2

end
end AlpogeBuckmaster.Translation.PotentialCyl
