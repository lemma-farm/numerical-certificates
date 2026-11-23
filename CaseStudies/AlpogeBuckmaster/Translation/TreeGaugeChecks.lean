import Auxiliary.TreeGaugeMoments
import Translation.TreeGaugeMoments
import Translation.TreeGaugeReal

namespace AlpogeBuckmaster.Translation.TreeGauge
open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CellCert.CellCoordinates
noncomputable section

/-- Each row uses the entries through its own polynomial degree. Pad to the
maximum row width, including zero width when there are no pressure rows. -/
def pressureWidth (p : Fin rows → PressureFace) : ℕ :=
  Finset.univ.sup (fun r => (p r).degree+1)

def pressurePrimitive (p : Fin rows → PressureFace) (bound : Fin rows → ℝ)
    (extra : ℕ) (r : Fin rows) : ℝ :=
  let width := pressureWidth p
  let coef : Tensor (Mat rows width) := fun a =>
    let face := p (a 0)
    if (a 1).val < face.degree+1 then face.testCoef face.degree (a 1).val else 0
  let atBound : Tensor (Vec rows) := fun a => bound (a 0)
  ((primitive rows width extra).eval (.cons coef (.cons atBound .nil))).get .here (vecCoord r)

theorem pressurePrimitive_eq (p : Fin rows → PressureFace) (bound : Fin rows → ℝ)
    (extra : ℕ) (r : Fin rows) :
    pressurePrimitive p bound extra r = (p r).anti extra (bound r) := by
  let face := p r
  let term (j : ℕ) := face.testCoef face.degree j * (bound r)^(j+extra) / ((j+extra : ℕ) : ℝ)
  unfold pressurePrimitive
  dsimp only
  rw [primitive_eval]
  change (∑ j : Fin (pressureWidth p),
    (if j.val < face.degree+1 then face.testCoef face.degree j.val else 0) *
      (bound r)^(j.val+extra) / ((j.val+extra : ℕ) : ℝ)) = _
  have hwidth : face.degree+1 ≤ pressureWidth p :=
    Finset.le_sup (f := fun r => (p r).degree+1) (Finset.mem_univ r)
  calc
    _ = ∑ j : Fin (pressureWidth p), if j.val < face.degree+1 then term j.val else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val < face.degree+1 <;> simp [hj,term]
    _ = ∑ j ∈ Finset.range (pressureWidth p), if j < face.degree+1 then term j else 0 :=
      Fin.sum_univ_eq_sum_range (fun j => if j < face.degree+1 then term j else 0) _
    _ = _ := by
      rw [← Finset.sum_filter]
      have filtered : (Finset.range (pressureWidth p)).filter (· < face.degree+1) =
          Finset.range (face.degree+1) := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_range]
        exact ⟨And.right,fun hj => ⟨lt_of_lt_of_le hj hwidth,hj⟩⟩
      rw [filtered]
      rfl

def pressureEnds (p : Fin rows → PressureFace) (r : Fin rows) : ℝ × ℝ :=
  let hi := pressurePrimitive p (fun r => (p r).high)
  let lo := pressurePrimitive p (fun r => (p r).low)
  if (p r).radial then (hi 1 r - lo 1 r,0) else (hi 2 r,lo 2 r)

private theorem pressureEnds_eq (p : Fin rows → PressureFace) (r : Fin rows) :
    pressureEnds p r = ((p r).top,(p r).bottom) := by
  cases h : (p r).radial <;>
    simp [pressureEnds,pressurePrimitive_eq,PressureFace.top,PressureFace.bottom,h]

/-- Build each row of the direction table from the endpoint IDs, moments,
and the class label. The false endpoint is used once on a radial face. -/
def pressureDirections (G : GaugeKey.GaugeKeyValues) (label : Fin rows → ℤ × ℤ)
    (p : Fin rows → PressureFace) : Tensor (Mat rows G.count) :=
  fun u =>
    let r := u 0
    let c := u 1
    let (hi,lo) := pressureEnds p r
    if label r = G.classLabel c then
      G.endWeight c (label r) (p r).key (!(p r).radial) * hi -
        G.endWeight c (label r) (p r).key false * lo
    else 0

theorem pressureDirection_eq (G : GaugeKey.GaugeKeyValues) (label : Fin rows → ℤ × ℤ)
    (p : Fin rows → PressureFace) (r : Fin rows) (c : Fin G.count) :
    pressureDirections G label p (pairCoord r c) = G.dirReal c (label r) (p r).key := by
  change (let (hi,lo) := pressureEnds p r
    if label r = G.classLabel c then
      G.endWeight c (label r) (p r).key (!(p r).radial) * hi -
        G.endWeight c (label r) (p r).key false * lo
    else 0) = _
  rw [pressureEnds_eq]
  exact ((p r).direction_eq G (label r) c).symm

def incidenceFaces (G : GaugeKey.GaugeKeyValues) (e : Fin G.count) : PressureFace :=
  PressureFace.ofKey (G.deletedKey e).2

def gaugeIncidenceArgs (G : GaugeKey.GaugeKeyValues) (ε : ℝ) :
    Tuple Tensor [Mat G.count G.count,Vec G.count,Mat G.count G.count,R0] :=
  let p := incidenceFaces G
  incidenceArgs (pressureDirections G (fun e => (G.deletedKey e).1) p)
    (fun u => (pressureEnds p (u 0)).1) (fun u => (G.incidence (u 0) (u 1) : ℝ)) ε

def GaugeIncidenceChecks (G : GaugeKey.GaugeKeyValues) : Prop :=
  ∀ ε : ℝ, 0 < ε → allPositive [[G.count],[G.count,G.count]]
    ((incidenceChecks G.count).eval (gaugeIncidenceArgs G ε))

theorem gaugeIncidence_of_checks (G : GaugeKey.GaugeKeyValues)
    (press : ∀ e, pressureZero (G.deletedKey e).2 = true)
    (check : GaugeIncidenceChecks G) :
    (∀ e, G.deletedWeight e ≠ 0) ∧ (∀ e c, G.matrix e c = G.weightedIncidence e c) := by
  let p := incidenceFaces G
  let dir := pressureDirections G (fun e => (G.deletedKey e).1) p
  let w : Tensor (Vec G.count) := fun u => (pressureEnds p (u 0)).1
  let inc : Tensor (Mat G.count G.count) := fun u => (G.incidence (u 0) (u 1) : ℝ)
  have key (e : Fin G.count) : (p e).key = (G.deletedKey e).2 :=
    PressureFace.ofKey_key _ (press e)
  have weight (e : Fin G.count) : w (vecCoord e) = G.deletedWeight e := by
    change (pressureEnds p e).1 = GaugeKey.GaugeKeyValues.keyWeight (G.deletedKey e).2
    rw [pressureEnds_eq,← key, (p e).weight_eq]
  have direction (e c : Fin G.count) :
      dir (pairCoord e c) = G.dirReal c (G.deletedKey e).1 (G.deletedKey e).2 := by
    change pressureDirections G _ p (pairCoord e c) = _
    rw [pressureDirection_eq,key]
  have positiveRows (out : Tuple Tensor [Vec G.count,Mat G.count G.count])
      (h : allPositive [[G.count],[G.count,G.count]] out) :
      (∀ e, 0 < out.get .here (vecCoord e)) ∧
        (∀ e c, 0 < out.get (.next .here) (pairCoord e c)) := by
    cases out with | cons a t =>
    cases t with | cons b t =>
    cases t
    exact ⟨fun e => h.1 _,fun e c => h.2.1 _⟩
  have positive (ε : ℝ) (hε : 0 < ε) :
      let out := (incidenceChecks G.count).eval (incidenceArgs dir w inc ε)
      (∀ e, 0 < out.get .here (vecCoord e)) ∧
        (∀ e c, 0 < out.get (.next .here) (pairCoord e c)) :=
    positiveRows _ (check ε hε)
  constructor
  · intro e
    have v := (positive 1 zero_lt_one).1 e
    rw [incidence_weight_eval,weight] at v
    exact abs_pos.mp v
  · intro e c
    have eq : G.dirReal c (G.deletedKey e).1 (G.deletedKey e).2 =
        G.deletedWeight e * (G.incidence e c : ℝ) := by
      apply eq_of_abs_slack
      intro ε hε
      have v := (positive ε hε).2 e c
      rw [incidence_eq_eval,direction,weight] at v
      exact v
    change ((G.dirReal c (G.deletedKey e).1 (G.deletedKey e).2 : ℝ) : ℂ) =
      (G.deletedWeight e : ℂ) * (G.incidence e c : ℂ)
    exact_mod_cast eq

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {R : CellCalculus.CellCalculusEntry D}

abbrev PressureRow (R : CellCalculus.CellCalculusEntry D) :=
  {a : SkeletonRow R // pressureZero (rowKey R a) = true}

def gaugeCoverArgs (G : GaugeKey.GaugeKeyValues) (rows : PressureRow R ≃ Fin n) (ε : ℝ) :
    Tuple Tensor [Mat n G.count,Vec n,R0] :=
  let p := fun r => PressureFace.ofKey (rowKey R (rows.symm r).val)
  coverArgs (pressureDirections G (fun r => rowLabel R (rows.symm r).val) p)
    (fun u => let e := pressureEnds p (u 0); e.1-e.2) ε

def GaugeCoverChecks (G : GaugeKey.GaugeKeyValues) (rows : PressureRow R ≃ Fin n) : Prop :=
  ∀ ε : ℝ, 0 < ε → allPositive [[n]] ((coverChecks n G.count).eval (gaugeCoverArgs G rows ε))

theorem gaugeCover_of_checks (T : TreeEntry D R) (rows : PressureRow R ≃ Fin n)
    (check : GaugeCoverChecks T.gauge rows) (a : PressureRow R) :
    ∑ c, T.gauge.dirReal c (rowLabel R a.val) (rowKey R a.val) =
      GaugeKey.unitMoment (rowKey R a.val) := by
  let G := T.gauge
  let p (r : Fin n) := PressureFace.ofKey (rowKey R (rows.symm r).val)
  let label (r : Fin n) := rowLabel R (rows.symm r).val
  let dir := pressureDirections G label p
  let unit : Tensor (Vec n) := fun u => let e := pressureEnds p (u 0); e.1-e.2
  have key : (p (rows a)).key = rowKey R a.val := by
    dsimp only [p]
    rw [rows.symm_apply_apply]
    exact PressureFace.ofKey_key _ a.property
  have dirEq (c : Fin G.count) :
      dir (pairCoord (rows a) c) = G.dirReal c (rowLabel R a.val) (rowKey R a.val) := by
    change pressureDirections G label p (pairCoord (rows a) c) = _
    rw [pressureDirection_eq,key]
    dsimp only [label]
    rw [rows.symm_apply_apply]
  have unitEq : unit (vecCoord (rows a)) = GaugeKey.unitMoment (rowKey R a.val) := by
    change (pressureEnds p (rows a)).1 - (pressureEnds p (rows a)).2 = _
    rw [pressureEnds_eq]
    exact (p (rows a)).unit_eq.symm.trans (congrArg GaugeKey.unitMoment key)
  apply eq_of_abs_slack
  intro ε hε
  have positiveAt (out : Tuple Tensor [Vec n]) (h : allPositive [[n]] out) :
      0 < out.get .here (vecCoord (rows a)) := by
    cases out with | cons a t =>
    cases t
    exact h.1 _
  have positive := positiveAt _ (check ε hε)
  change 0 < ((coverChecks n G.count).eval (coverArgs dir unit ε)).get .here (vecCoord (rows a)) at positive
  simpa only [cover_eval,dirEq,unitEq] using positive

end
end AlpogeBuckmaster.Translation.TreeGauge
