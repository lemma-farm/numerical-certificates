import Certificate.EnergyLeafFaceRows
import Translation.EnergyLeafMoments
import Translation.CellCalculusLayoutSides
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.EnergyLeaf.FaceRows
open NumericalCertificates RealNode CellPolynomials MeasureTheory
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
noncomputable section

private def point : Coord [] := fun i => Fin.elim0 i
private local instance : Subsingleton (Coord []) :=
  ⟨fun _ _ => by funext i; exact Fin.elim0 i⟩

/-- The scalar output of a singleton-output map. -/
def value (f : TensorMap [P] [C0]) (p : Tensor P) : ℂ :=
  (f.eval (.cons p .nil)).get .here point

private def component (f : TensorMap [P] [R0]) (p : Tensor P) : ℝ :=
  (f.eval (.cons p .nil)).get .here point

def series {q : ℕ} (u : Tensor (Vec (q+1))) (x : ℝ) : ℝ :=
  ∑ i : Fin (q+1), u (vecCoord i) * x ^ i.val

private def PowerForm.function (form : PowerForm) (f : ℝ → ℝ) : ℝ → ℝ :=
  match form with
  | .plain => f
  | .derivative => deriv f
  | .radialDerivative => deriv fun x => x * f x

private def PowerForm.factor (form : PowerForm) (i : ℕ) : ℝ :=
  match form with
  | .plain => 1
  | .derivative => i
  | .radialDerivative => i + 1

private def PowerForm.power (form : PowerForm) (i : ℕ) : ℕ :=
  match form with
  | .derivative => i-1
  | _ => i

private theorem form_series {q : ℕ} (u : Tensor (Vec (q+1))) (form : PowerForm) (x : ℝ) :
    form.function (series u) x =
      ∑ i : Fin (q+1), u (vecCoord i) * form.factor i.val * x ^ form.power i.val := by
  cases form with
  | plain => simp [PowerForm.function, PowerForm.factor, PowerForm.power, series]
  | derivative =>
      change deriv (fun y => ∑ i : Fin (q+1), u (vecCoord i) * y ^ i.val) x = _
      rw [deriv_fun_sum]
      · apply Finset.sum_congr rfl
        intro i _
        convert ((hasDerivAt_pow i.val x).const_mul (u (vecCoord i))).deriv using 1
        simp [PowerForm.factor, PowerForm.power, mul_assoc]
      · intro i _
        fun_prop
  | radialDerivative =>
      change deriv (fun x => x * series u x) x = _
      have h : (fun x => x * series u x) =
          fun x => ∑ i : Fin (q+1), u (vecCoord i) * x ^ (i.val+1) := by
        funext x
        simp only [series, Finset.mul_sum, pow_succ]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h, deriv_fun_sum]
      · apply Finset.sum_congr rfl
        intro i _
        convert ((hasDerivAt_pow (i.val+1) x).const_mul (u (vecCoord i))).deriv using 1
        simp [PowerForm.factor, PowerForm.power, mul_assoc]
      · intro i _
        fun_prop

private theorem integral_series {q d : ℕ} (u : Tensor (Vec (q+1)))
    (v : Tensor (Vec (d+1))) {lo hi : ℝ} (hab : lo ≤ hi) (form : PowerForm) :
    (∫ x in Set.Icc lo hi, form.function (series u) x * series v x) =
      ∑ i : Fin (q+1), ∑ j : Fin (d+1), u (vecCoord i) * v (vecCoord j) * form.factor i.val *
        powerMoment lo hi (form.power i.val+j.val) := by
  let coefficient (i : Fin (q+1)) (j : Fin (d+1)) :=
    u (vecCoord i) * v (vecCoord j) * form.factor i.val
  let g (i : Fin (q+1)) (j : Fin (d+1)) (x : ℝ) :=
    coefficient i j * x ^ (form.power i.val+j.val)
  have cont (i : Fin (q+1)) (j : Fin (d+1)) : Continuous (g i j) := by dsimp [g]; fun_prop
  have h (x : ℝ) : form.function (series u) x * series v x = ∑ i, ∑ j, g i j x := by
    rw [form_series]
    unfold series
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [g, coefficient, pow_add]; ring
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ =>
    (continuous_finsetSum _ fun j _ => cont i j).continuousOn.integrableOn_compact isCompact_Icc)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (cont i j).continuousOn.integrableOn_compact isCompact_Icc)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [show g i j = fun x => _ from rfl, integral_const_mul, integral_Icc_pow hab]

private def PowerForm.exponent (form : PowerForm) (i j : ℕ) : ℤ :=
  match form with
  | .derivative => (i : ℤ)+j
  | _ => (i : ℤ)+j+1

private theorem exponent_eq (form : PowerForm) (i j : ℕ) (hi : form = .derivative → i ≠ 0) :
    form.exponent i j = ((form.power i+j+1 : ℕ) : ℤ) := by
  cases form with
  | plain => simp [PowerForm.exponent, PowerForm.power]
  | derivative =>
      have h := hi rfl
      have hm : i-1+j+1 = i+j := by omega
      change (i : ℤ)+j = ((i-1+j+1 : ℕ) : ℤ)
      rw [hm, Nat.cast_add]
  | radialDerivative => simp [PowerForm.exponent, PowerForm.power]

private def PowerForm.rawFactor (form : PowerForm) (i : ℕ) : ℝ :=
  match form with
  | .plain => ((1 : ℤ) : ℝ)
  | .derivative => ((i : ℤ) : ℝ)
  | .radialDerivative => (((i : ℤ)+1 : ℤ) : ℝ)

set_option maxHeartbeats 1000000 in
private theorem moment_raw {q d : ℕ} (form : PowerForm) (u : Tensor (Vec (q+1)))
    (v : Tensor (Vec (d+1))) (lo hi : ℝ) :
    ((moment q d form).eval (.cons u (.cons v
      (.cons (fun _ => lo) (.cons (fun _ => hi) .nil))))).get .here point =
    ∑ i : Coord [q+1], ∑ j : Coord [d+1], ∑ _ : Coord [], ∑ _ : Coord [],
      let exp := form.exponent (i 0).val (j 0).val
      ((u i * v j * form.rawFactor (i 0).val *
        ((hi ^ exp.toNat - lo ^ exp.toNat) / (exp : ℝ)) : ℝ) : ℂ) := by
  cases form <;> rfl

private theorem moment_eval {q d : ℕ} (form : PowerForm) (u : Tensor (Vec (q+1)))
    (v : Tensor (Vec (d+1))) {lo hi : ℝ} (hab : lo ≤ hi) :
    ((moment q d form).eval (.cons u (.cons v
      (.cons (fun _ => lo) (.cons (fun _ => hi) .nil))))).get .here point =
      ((∫ x in Set.Icc lo hi, form.function (series u) x * series v x : ℝ) : ℂ) := by
  rw [moment_raw]
  simp only [sumVector, Fintype.sum_subsingleton _ point, integral_series u v hab form,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let exp := form.exponent i.val j.val
  change ((u (vecCoord i) * v (vecCoord j) * form.rawFactor i.val *
      ((hi ^ exp.toNat - lo ^ exp.toNat) / (exp : ℝ)) : ℝ) : ℂ) = _
  have hf : form.rawFactor i.val = form.factor i.val := by
    cases form <;> simp [PowerForm.rawFactor, PowerForm.factor]
  rw [hf]
  by_cases h : form = .derivative ∧ i.val = 0
  · obtain ⟨rfl, h⟩ := h
    simp [PowerForm.factor, h]
  · have he : exp = ((form.power i.val+j.val+1 : ℕ) : ℤ) :=
      exponent_eq form i.val j.val (fun hform hi => h ⟨hform, hi⟩)
    rw [he, Int.toNat_natCast, Int.cast_natCast]
    simp [powerMoment]

private theorem endpoint_eval {q : ℕ} (radial : Bool) (u : Tensor (Vec (q+1))) (x : ℝ) :
    ((endpoint q radial).eval (.cons u (.cons (fun _ => x) .nil))).get .here point =
      ((if radial then x * series u x else series u x : ℝ) : ℂ) := by
  cases radial
  · change (∑ i : Coord [q+1], ∑ _ : Coord [], ((u i * x ^ ((i 0).val : ℤ).toNat : ℝ) : ℂ)) = _
    simp [Fintype.sum_subsingleton _ point, sumVector, series, Complex.ofReal_sum, vecCoord]
  · change (∑ i : Coord [q+1], ∑ _ : Coord [], ((u i * x ^ (((i 0).val : ℤ)+1).toNat : ℝ) : ℂ)) = _
    simp only [Fintype.sum_subsingleton _ point, sumVector, series, ↓reduceIte,
      Finset.mul_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((u (vecCoord i) * x ^ ((i.val : ℤ)+1).toNat : ℝ) : ℂ) = _
    rw [show (i.val : ℤ)+1 = ((i.val+1 : ℕ) : ℤ) by push_cast; rfl]
    simp only [Int.toNat_natCast, pow_succ]
    norm_cast
    ring

private theorem singleton {ty : TensorTy} (t : Tuple Tensor [ty]) :
    t = .cons (t.get .here) .nil := by
  cases t with | cons z tail => cases tail; rfl

def selected {P : TensorTy} {q : ℕ} (f : TensorMap [P] [Vec (q+1)]) (p : Tensor P) :=
  (f.eval (.cons p .nil)).get .here

private def limits (lo hi : ℝ) : Tuple Tensor [R0,R0] :=
  .cons (fun _ => lo) (.cons (fun _ => hi) .nil)

def boxWalls (K : CellBox) : Tuple Tensor Walls :=
  .cons (fun _ => K.r₁) (.cons (fun _ => K.r₂) (limits K.z₁ K.z₂))

/-- Exact link from a projected segment basis row to the paper's test polynomial. -/
structure SideTest.Matches {P : TensorTy} (a : SideTest P) (p : Tensor P)
    (S : FaceSegment) (d : ℕ) : Prop where
  bounds : a.bounds.eval (.cons p .nil) = limits S.lo S.hi
  ordered : S.lo ≤ S.hi
  polynomial : series (selected a.coefficients p) = S.test d

/-- Identify which occurrence in the paper's double sum owns this column. -/
def TraceLink {P : TensorTy} (p : Tensor P) (L : CellLayout) (x : L.Datum)
    (e : Fin 4) {D : ℕ} (unit : Fin L.segCount → Fin D → L.Datum)
    (data : Option (SideTest P)) : Prop :=
  match data with
  | none => ∀ s ∈ L.sideSegments e, ∀ d, unit s d ≠ x
  | some data =>
      ∃ s ∈ L.sideSegments e, ∃ d : Fin D, data.Matches p (L.segment s) d.val ∧
        ∀ t ∈ L.sideSegments e, ∀ j, unit t j = x ↔ t = s ∧ j = d

/-- Match the static column selectors with the corresponding native datum.
The polynomial and geometry links refer to projections of the same tensor. -/
structure Column.Matches {P : TensorTy} (data : Column P) (p : Tensor P) (L : CellLayout)
    (x : L.Datum) (n : L.modes) : Prop where
  corner : ∀ i j a, data.corner i j a = true ↔
    ∃ c, L.cellCorner i j = some c ∧ CellDatum.cornerVelocity n c a = x
  gradient : ∀ e a, TraceLink p L x e (fun s d => CellDatum.sideGradient n s a d) (data.gradient e a)
  velocity : ∀ e a, TraceLink p L x e (fun s d => CellDatum.sideVelocity n s a d) (data.velocity e a)

private theorem zero_eval (p : Tensor P) : value (zero P) p = 0 := by
  change (⟨((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)⟩ : ℂ) = _
  apply Complex.ext <;> simp

private theorem trace_eval {P : TensorTy} {q D : ℕ}
    (p : Tensor P) (L : CellLayout) (x : L.Datum) (e : Fin 4)
    (unit : Fin L.segCount → Fin D → L.Datum) (data : Option (SideTest P))
    (link : TraceLink p L x e unit data) (u : TensorMap [P] [Vec (q+1)])
    (form : PowerForm) :
    value (sideTerm P q u form data) p =
      ∑ s ∈ L.sideSegments e, ∑ d : Fin D,
        (L.segmentTestPair s (form.function (series (selected u p))) d.val : ℂ) *
          L.unitAt (unit s d) x := by
  classical
  have unit_eval (s : Fin L.segCount) (d : Fin D) :
      L.unitAt (unit s d) x = if unit s d = x then 1 else 0 := by
    simp [CellLayout.unitAt, Pi.single_apply, eq_comm]
  cases data with
  | none =>
      rw [sideTerm, zero_eval]
      exact (Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun d _ => by
        simp [unit_eval, link s hs d]).symm
  | some data =>
      obtain ⟨s, hs, d, hm, hunit⟩ := link
      rw [sideTerm]
      unfold value
      rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval, hm.bounds,
        singleton (u.eval _), singleton (data.coefficients.eval _)]
      change ((moment q data.degree form).eval (.cons (selected u p)
        (.cons (selected data.coefficients p) (limits (L.segment s).lo (L.segment s).hi)))).get
          .here point = _
      rw [show ((moment q data.degree form).eval (.cons (selected u p)
        (.cons (selected data.coefficients p) (limits (L.segment s).lo (L.segment s).hi)))).get
          .here point = _ from moment_eval form (selected u p) (selected data.coefficients p) hm.ordered,
        hm.polynomial]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single d]
        · have hx := (hunit s hs d).mpr ⟨rfl,rfl⟩
          rw [unit_eval, ite_eq_left hx, mul_one, CellLayout.segmentTestPair]
        · intro j _ hj
          simp [unit_eval, hunit s hs j, hj]
        · simp
      · intro t ht hts
        exact Finset.sum_eq_zero fun j _ => by simp [unit_eval, hunit t ht j, hts]
      · exact fun h => (h hs).elim

private theorem corner_eval {P : TensorTy} {q : ℕ}
    (p : Tensor P) (L : CellLayout) (x : L.Datum) (n : L.modes)
    (data : Column P) (h : data.Matches p L x n) (i j : Fin 2) (a : Fin 3)
    (u : TensorMap [P] [Vec (q+1)]) (radial : Bool) (w : TensorMap [P] [R0]) :
    value (cornerTerm P q u radial (data.corner i j a) w) p =
      ((if radial then component w p * series (selected u p) (component w p)
        else series (selected u p) (component w p) : ℝ) : ℂ) *
        L.cornerAt n i j a x := by
  classical
  have gate : L.cornerAt n i j a x = if data.corner i j a then 1 else 0 := by
    rw [CellLayout.cornerAt]
    cases hc : L.cellCorner i j with
    | none =>
        have hfalse : data.corner i j a ≠ true := by
          intro ht
          obtain ⟨c, hh, _⟩ := (h.corner i j a).mp ht
          simp [hc] at hh
        simp [hfalse]
    | some c =>
        have hg : data.corner i j a = true ↔ CellDatum.cornerVelocity n c a = x := by
          simpa [hc] using h.corner i j a
        simp [hg, CellLayout.unitAt, Pi.single_apply, eq_comm]
  rw [gate]
  by_cases hc : data.corner i j a = true
  · rw [cornerTerm, ite_eq_left hc, ite_eq_left hc, mul_one]
    unfold value
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, singleton (u.eval _), singleton (w.eval _)]
    have hscalar : (w.eval (.cons p .nil)).get .here = fun _ => component w p := by
      funext z
      rw [Subsingleton.elim z point]
      rfl
    rw [hscalar]
    exact endpoint_eval radial (selected u p) (component w p)
  · simp [cornerTerm, hc, zero_eval]

private theorem combine_eval (p : Tensor P) (u v w : TensorMap [P] [C0]) (s t j : ℤ) :
    value (combine P u v w s t j) p =
      (s : ℂ) * value u p + t * value v p + j * value w p := by
  unfold value combine
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval,
    singleton (u.eval _), singleton (v.eval _), singleton (w.eval _)]
  let a := (u.eval (.cons p .nil)).get .here
  let b := (v.eval (.cons p .nil)).get .here
  let c := (w.eval (.cons p .nil)).get .here
  change (∑ i : Coord [], ∑ k : Coord [], ∑ l : Coord [],
    (((s : ℝ) : ℂ) * a i + ((t : ℝ) : ℂ) * b k + ((j : ℝ) : ℂ) * c l)) = _
  simp [Fintype.sum_subsingleton _ point, a, b, c, Tuple.get]

private theorem turn_eval (p : Tensor P) (u v : TensorMap [P] [C0]) (k s : ℤ) :
    value (turn P u v k s) p = (k : ℂ) * Complex.I * value u p + s * value v p := by
  unfold value turn
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, singleton (u.eval _), singleton (v.eval _)]
  let a := (u.eval (.cons p .nil)).get .here
  let b := (v.eval (.cons p .nil)).get .here
  have im : (⟨0, (k : ℝ)⟩ : ℂ) = (k : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  change (∑ i : Coord [], ∑ j : Coord [],
    ((⟨0, (k : ℝ)⟩ : ℂ) * a i + ((s : ℝ) : ℂ) * b j)) = _
  simp [Fintype.sum_subsingleton _ point, im, a, b, Tuple.get]

private theorem divideByRadius_eval (p : Tensor P) (u : TensorMap [P] [C0])
    (r : TensorMap [P] [R0]) :
    value (divideByRadius P u r) p = ((1 / component r p : ℝ) : ℂ) * value u p := by
  unfold value divideByRadius component
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, singleton (u.eval _), singleton (r.eval _)]
  let a := (u.eval (.cons p .nil)).get .here
  let b := (r.eval (.cons p .nil)).get .here
  change (∑ i : Coord [], ∑ j : Coord [], ((1 / b j : ℝ) : ℂ) * a i) = _
  simp [Fintype.sum_subsingleton _ point, a, b, Tuple.get]

private theorem wall_eval (p : Tensor P) (walls : TensorMap [P] Walls) (K : CellBox)
    (hw : walls.eval (.cons p .nil) = boxWalls K) (e : Fin 4) :
    component (wall walls e) p =
      if e.val = 0 then K.r₁ else if e.val = 1 then K.r₂ else if e.val = 2 then K.z₁ else K.z₂ := by
  unfold component wall
  rw [TensorMap.pipeMaps_eval, hw]
  fin_cases e <;> rfl

/-- The two volume rows and physical endpoints are read from the same tensor. -/
structure VolumeMatches {P : TensorTy} {q : ℕ} (p : Tensor P) (L : CellLayout) (l : ℕ)
    (radial height : TensorMap [P] [Vec (q+1)]) (walls : TensorMap [P] Walls) : Prop where
  radial : series (selected radial p) = L.bases.radialPoly l
  height : series (selected height p) = L.bases.heightPoly l
  walls : walls.eval (.cons p .nil) = boxWalls L.box

private theorem baseEntry_eval {P : TensorTy} {q : ℕ} (p : Tensor P) (L : CellLayout)
    (x : L.Datum) (n : L.modes) (e : Fin 4) (a b : Fin 3) (l : ℕ)
    (radial height : TensorMap [P] [Vec (q+1)]) (walls : TensorMap [P] Walls) (data : Column P)
    (hm : VolumeMatches p L l radial height walls) (hc : data.Matches p L x n) :
    value (baseEntry P q radial height walls data (n.val * L.order) e a b) p =
      L.faceBaseRow n e a b l x := by
  let u := if e.val < 2 then height else radial
  let f := if e.val < 2 then L.bases.heightPoly l else L.bases.radialPoly l
  have hu : series (selected u p) = f := by
    by_cases he : e.val < 2 <;> simp [u, f, he, hm.height, hm.radial]
  have velocity (c : Fin 3) (form : PowerForm) :
      value (sideTerm P q u form (data.velocity e c)) p =
        L.sideVelocityRow n e c (form.function f) x := by
    rw [trace_eval p L x e (fun s d => CellDatum.sideVelocity n s c d) _ (hc.velocity e c), hu]
    simp only [CellLayout.sideVelocityRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have gradient :
      value (sideTerm P q u .plain (data.gradient e a)) p = L.sideGradientRow n e a f x := by
    rw [trace_eval p L x e (fun s d => CellDatum.sideGradient n s a d) _ (hc.gradient e a), hu]
    simp only [CellLayout.sideGradientRow, PowerForm.function, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have azimuth :
      value (if a = 0 then turn P (sideTerm P q u .plain (data.velocity e 0))
          (sideTerm P q u .plain (data.velocity e 1)) (n.val * L.order) (-1)
        else if a = 1 then turn P (sideTerm P q u .plain (data.velocity e 1))
          (sideTerm P q u .plain (data.velocity e 0)) (n.val * L.order) 1
        else turn P (sideTerm P q u .plain (data.velocity e a)) (zero P) (n.val * L.order) 0) p =
        L.turnSideRow n e a f x := by
    have kcast : ((n.val * L.order : ℤ) : ℂ) = (Breakdown.CellCert.CellAnalysis.azimuth L.order n : ℂ) := by
      unfold Breakdown.CellCert.CellAnalysis.azimuth
      push_cast; rfl
    unfold CellLayout.turnSideRow
    by_cases h0 : a = 0
    · simp [h0, turn_eval, velocity, PowerForm.function, kcast, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]
    · by_cases h1 : a = 1
      · simp [h1, turn_eval, velocity, PowerForm.function, kcast, Pi.smul_apply, smul_eq_mul]
      · have h2 : a = 2 := by omega
        simp [h2, turn_eval, velocity, PowerForm.function, kcast, Pi.smul_apply, smul_eq_mul]
  have cornerHeight (i j : Fin 2) (c : Fin 3) (z : Fin 4) :
      value (cornerTerm P q height false (data.corner i j c) (wall walls z)) p =
        (L.bases.heightPoly l (component (wall walls z) p) : ℂ) * L.cornerAt n i j c x := by
    rw [corner_eval p L x n data hc, hm.height]
    rfl
  have cornerRadial (i j : Fin 2) (c : Fin 3) (r : Fin 4) :
      value (cornerTerm P q radial true (data.corner i j c) (wall walls r)) p =
        ((component (wall walls r) p * L.bases.radialPoly l (component (wall walls r) p) : ℝ) : ℂ) *
          L.cornerAt n i j c x := by
    rw [corner_eval p L x n data hc, hm.radial]
    rfl
  have w0 : component (wall walls 0) p = L.box.r₁ :=
    wall_eval p walls L.box hm.walls 0
  have w1 : component (wall walls 1) p = L.box.r₂ :=
    wall_eval p walls L.box hm.walls 1
  have w2 : component (wall walls 2) p = L.box.z₁ :=
    wall_eval p walls L.box hm.walls 2
  have w3 : component (wall walls 3) p = L.box.z₂ :=
    wall_eval p walls L.box hm.walls 3
  unfold baseEntry CellLayout.faceBaseRow
  by_cases he : e.val < 2
  · have hv (form : PowerForm) :
        value (sideTerm P q height form (data.velocity e a)) p =
          L.sideVelocityRow n e a (form.function (L.bases.heightPoly l)) x := by
      simpa only [u, f, ite_eq_left he] using velocity a form
    have hg :
        value (sideTerm P q height .plain (data.gradient e a)) p =
          L.sideGradientRow n e a (L.bases.heightPoly l) x := by
      simpa only [u, f, ite_eq_left he] using gradient
    have ht := azimuth
    simp only [u, f, ite_eq_left he] at ht
    simp only [ite_eq_left he]
    by_cases hb : b = 2
    · simp [hb, combine_eval, cornerHeight, w2, w3, hv, PowerForm.function,
        CellLayout.sideRadialIndex, sub_eq_add_neg]
    · by_cases hb' : b = 1
      · have hz : component (wall walls e) p = L.sideRadius e := by
          rw [wall_eval p walls L.box hm.walls, CellLayout.sideRadius]
          have h : e.val = 0 ∨ e.val = 1 := by omega
          rcases h with h | h <;> simp [h]
        simp [hb', divideByRadius_eval, ht, hz, smul_eq_mul]
      · simp [hb, hb', hg]
  · have hv (form : PowerForm) :
        value (sideTerm P q radial form (data.velocity e a)) p =
          L.sideVelocityRow n e a (form.function (L.bases.radialPoly l)) x := by
      simpa only [u, f, ite_eq_right he] using velocity a form
    have hg :
        value (sideTerm P q radial .plain (data.gradient e a)) p =
          L.sideGradientRow n e a (L.bases.radialPoly l) x := by
      simpa only [u, f, ite_eq_right he] using gradient
    have ht := azimuth
    simp only [u, f, ite_eq_right he] at ht
    simp only [ite_eq_right he]
    by_cases hb : b = 0
    · simp [hb, combine_eval, cornerRadial, w0, w1, hv, PowerForm.function,
        CellLayout.sideHeightIndex, smul_eq_mul, sub_eq_add_neg]
    · by_cases hb' : b = 1
      · simp [hb', ht]
      · simp [hb, hb', hg]

/-- Exact finite evaluation of a strain face row at one datum, including both
trace-free normal directions. -/
theorem strainEntry_eval {P : TensorTy} {q : ℕ} (p : Tensor P) (L : CellLayout)
    (x : L.Datum) (n : L.modes) (e : Fin 4) (a b : Fin 3) (l : ℕ)
    (radial height : TensorMap [P] [Vec (q+1)]) (walls : TensorMap [P] Walls) (data : Column P)
    (hm : VolumeMatches p L l radial height walls) (hc : data.Matches p L x n) :
    value (strainEntry P q radial height walls data (n.val * L.order) e a b) p =
      L.strainFaceRow n e a b l x := by
  unfold strainEntry CellLayout.strainFaceRow
  let hbase := fun a b => baseEntry_eval p L x n e a b l radial height walls data hm hc
  by_cases h₀ : e.val < 2 ∧ a = 0 ∧ b = 0
  · rw [ite_eq_left h₀, ite_eq_left h₀, combine_eval, hbase, hbase, zero_eval]
    simp [add_comm]
  · rw [ite_eq_right h₀, ite_eq_right h₀]
    by_cases h₂ : 2 ≤ e.val ∧ a = 2 ∧ b = 2
    · rw [ite_eq_left h₂, ite_eq_left h₂, combine_eval, hbase, hbase, zero_eval]
      simp [add_comm]
    · rw [ite_eq_right h₂, ite_eq_right h₂, hbase]

theorem Column.empty_matches {P : TensorTy} (p : Tensor P) (L : CellLayout) (n : L.modes)
    (x : L.Datum)
    (hc : ∀ c a, CellDatum.cornerVelocity n c a ≠ x)
    (hg : ∀ s a d, CellDatum.sideGradient n s a d ≠ x)
    (hv : ∀ s a d, CellDatum.sideVelocity n s a d ≠ x) :
    (Column.empty P).Matches p L x n := by
  constructor
  · simp [Column.empty, hc]
  · exact fun _ a s _ d => hg s a d
  · exact fun _ a s _ d => hv s a d

theorem Column.cornerEntry_matches {P : TensorTy} (p : Tensor P) (L : CellLayout)
    (n : L.modes) (i j : Fin 2) (a : Fin 3) (c : Fin L.cornerCount)
    (link : ∀ r z, L.cellCorner r z = some c ↔ r = i ∧ z = j) :
    (Column.cornerEntry P i j a).Matches p L (CellDatum.cornerVelocity n c a) n := by
  constructor
  · intro r z b
    simp [Column.cornerEntry, CellDatum.cornerVelocity, link, and_assoc]
  · intro e b s hs d
    simp [CellDatum.sideGradient, CellDatum.cornerVelocity]
  · intro e b s hs d
    simp [CellDatum.sideVelocity, CellDatum.cornerVelocity]

theorem Column.gradientEntry_matches {P : TensorTy} (p : Tensor P) (L : CellLayout)
    (n : L.modes) (s : Fin L.segCount) (a : Fin 3) (d : Fin (L.degSide+1))
    (sides : Fin 4 → Bool) (link : ∀ e, sides e = true ↔ s ∈ L.sideSegments e)
    (test : SideTest P) (checked : test.Matches p (L.segment s) d.val) :
    (Column.gradientEntry P sides a test).Matches p L (CellDatum.sideGradient n s a d) n := by
  constructor
  · simp [Column.gradientEntry, Column.empty, CellDatum.sideGradient, CellDatum.cornerVelocity]
  · intro e b
    simp only [Column.gradientEntry]
    split
    · rename_i pass
      obtain ⟨hs, rfl⟩ := pass
      refine ⟨s, (link e).mp hs, d, checked, ?_⟩
      intro t ht j
      simp [CellDatum.sideGradient]
    · rename_i fail
      intro t ht j eq
      have h : t = s ∧ b = a ∧ j = d := by simpa [CellDatum.sideGradient] using eq
      exact fail ⟨(link e).mpr (h.1 ▸ ht), h.2.1⟩
  · intro e b t ht j
    simp [CellDatum.sideVelocity, CellDatum.sideGradient]

theorem Column.velocityEntry_matches {P : TensorTy} (p : Tensor P) (L : CellLayout)
    (n : L.modes) (s : Fin L.segCount) (a : Fin 3) (d : Fin (L.degSide+2))
    (sides : Fin 4 → Bool) (link : ∀ e, sides e = true ↔ s ∈ L.sideSegments e)
    (test : SideTest P) (checked : test.Matches p (L.segment s) d.val) :
    (Column.velocityEntry P sides a test).Matches p L (CellDatum.sideVelocity n s a d) n := by
  constructor
  · simp [Column.velocityEntry, Column.empty, CellDatum.sideVelocity, CellDatum.cornerVelocity]
  · intro e b t ht j
    simp [CellDatum.sideGradient, CellDatum.sideVelocity]
  · intro e b
    simp only [Column.velocityEntry]
    split
    · rename_i pass
      obtain ⟨hs, rfl⟩ := pass
      refine ⟨s, (link e).mp hs, d, checked, ?_⟩
      intro t ht j
      simp [CellDatum.sideVelocity]
    · rename_i fail
      intro t ht j eq
      have h : t = s ∧ b = a ∧ j = d := by simpa [CellDatum.sideVelocity] using eq
      exact fail ⟨(link e).mpr (h.1 ▸ ht), h.2.1⟩


/-- Use physical cell walls as the segment endpoints in the native layout. -/
def SideTest.onFace {P : TensorTy} {d : ℕ} (walls : TensorMap [P] Walls)
    (e : Fin 4) (coefficients : TensorMap [P] [Vec (d+1)]) : SideTest P where
  degree := d
  coefficients := coefficients
  bounds := if e.val < 2 then (wall walls 2).pairMaps (wall walls 3)
    else (wall walls 0).pairMaps (wall walls 1)

theorem SideTest.onFace_matches {P : TensorTy} {d : ℕ} (walls : TensorMap [P] Walls)
    (e : Fin 4) (coefficients : TensorMap [P] [Vec (d+1)]) (p : Tensor P) (K : CellBox)
    (hbox : IsCellBox K) (hw : walls.eval (.cons p .nil) = boxWalls K)
    (t : ℝ → ℝ → ℕ → ℕ → ℝ)
    (hcoef : ∀ j : Fin (d+1), selected coefficients p (vecCoord j) = (CellCalculusLayout.face K t e).testCoef d j.val) :
    (SideTest.onFace walls e coefficients).Matches p (CellCalculusLayout.face K t e) d := by
  constructor
  · have proj (i : Fin 4) :
        (wall walls i).eval (.cons p .nil) =
          .cons (fun _ => if i.val = 0 then K.r₁ else if i.val = 1 then K.r₂
            else if i.val = 2 then K.z₁ else K.z₂) .nil := by
      rw [singleton ((wall walls i).eval _)]
      congr 1
      funext o
      rw [Subsingleton.elim o point]
      exact wall_eval p walls K hw i
    fin_cases e <;> simp [SideTest.onFace, TensorMap.pairMaps_eval, proj, CellCalculusLayout.face, limits, Tuple.append]
  · exact (CellCalculusLayout.face_width hbox e).le
  · funext x
    change series (q := d) (selected coefficients p) x = _
    unfold series FaceSegment.test
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      change selected coefficients p (vecCoord j) * x^j.val = _
      rw [hcoef]



end
end AlpogeBuckmaster.Translation.EnergyLeaf.FaceRows
