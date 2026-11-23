import Certificate.ShapeValues
import Translation.FieldKeys
import Translation.RowShiftPhase
import Translation.ShiftNumbers

namespace AlpogeBuckmaster.Translation.ShapeValues
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
noncomputable section

attribute [local irreducible] Region.Mem frequency

def shiftData (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) : Tensor (ShiftEnclosure.Data s) :=
  (shiftView s (.here : Slot [Data s] _)).eval (.cons w .nil)

private theorem checks (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) (ε z σ y h) :
    let x : Tuple Tensor (Tests s) := .cons ε (.cons z (.cons σ (.cons y (.cons h .nil))))
    (certificate s).conclusion.Mem w x ↔
      (ShiftEnclosure.certificate s).conclusion.Mem (shiftData s w) x ∧
      allPositive [[]] ((frequency s).eval (.cons w
        ((ShiftEnclosure.projectSeed s).eval (.cons (shiftData s w) (.cons z .nil))))) := by
  dsimp only
  simp only [certificate, Region.inter_mem]
  unfold Region.Mem
  simp only [projectedArgs, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  rfl

/-- The frequency certificate carries the shift certificate on its first block. -/
def shiftWitness (s : ShiftEnclosure.Layout) (w : (certificate s).witness) :
    (ShiftEnclosure.certificate s).witness := by
  refine ⟨shiftData s w.val, ?_⟩
  intro xs hs
  cases xs with | cons ε xs =>
  cases xs with | cons z xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs with | cons h xs =>
  cases xs
  let x : Tuple Tensor (Tests s) := .cons ε (.cons z (.cons σ (.cons y (.cons h .nil))))
  have hp : (certificate s).premise.Mem w.val x := by
    unfold Region.Mem at hs ⊢
    exact hs
  exact ((checks s w.val ε z σ y h).mp (w.property x hp)).1

def periodAt (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) (q : Fin s.chart.parameters → ℝ) : ℝ :=
  (((frequency s).eval (.cons w (.cons (fun u => q (u 0)) .nil))).get .here (fun i => Fin.elim0 i))⁻¹

private theorem scalar_positive (v : Tuple Tensor [R0]) (h : allPositive [[]] v) (i : Coord []) :
    0 < v.get .here i := by
  cases v with | cons f tail => exact h.1 i

private theorem pass_period (s : ShiftEnclosure.Layout) (w : (certificate s).witness)
    (d : ExtendedCertificateData s.chart.parameters) (q : Fin s.chart.parameters → ℝ)
    (hq : q ∈ (ShiftEnclosure.withParameters s (shiftData s w.val) d).params) :
    0 < periodAt s w.val q := by
  have range := ShiftEnclosure.range_projectSeed s (shiftWitness s w)
  have hq' : q ∈ Set.range (fun (z : Fin s.chart.parameters → ℝ) i =>
      ((ShiftEnclosure.projectSeed s).eval (.cons (shiftData s w.val) (.cons (fun u => z (u 0)) .nil))).get
        .here (vecCoord i)) := by
    exact Eq.mpr (congrArg (fun S : Set (Fin s.chart.parameters → ℝ) => q ∈ S) range) hq
  obtain ⟨z,hz⟩ := hq'
  let seed : Tensor (Vec s.chart.parameters) := fun u => z (u 0)
  let x : Tuple Tensor (Tests s) := .cons (fun _ => 1) (.cons seed
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))
  have hp : (certificate s).premise.Mem w.val x := by
    unfold Region.Mem
    exact ⟨fun _ => zero_lt_one, trivial⟩
  have pass := ((checks s w.val (fun _ => 1) seed (fun _ => 0) (fun _ => 0) (fun _ => 0)).mp
    (w.property x hp)).2
  let p : Tuple Tensor [Vec s.chart.parameters] :=
    (ShiftEnclosure.projectSeed s).eval (.cons (shiftData s w.val) (.cons seed .nil))
  have same : p = .cons (fun u => q (u 0)) .nil := by
    cases e : p with | cons t tail =>
    cases tail
    congr 1
    funext u
    have eu : vecCoord (u 0) = u := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
    exact (congrArg (fun v : Tuple Tensor [Vec s.chart.parameters] => v.get .here u) e).symm.trans
      ((congrArg (p.get .here) eu).symm.trans (congrFun hz (u 0)))
  change allPositive [[]] ((frequency s).eval (.cons w.val p)) at pass
  rw [same] at pass
  exact inv_pos.mpr (scalar_positive _ pass _)

private def orbit (β : ℤ × ℤ) : Finset (ℤ × ℤ) := {β, -β, flipLabel β, -flipLabel β}

private theorem flip_neg (β : ℤ × ℤ) : flipLabel (-β) = -flipLabel β := by
  rfl

private theorem flip_flip (β : ℤ × ℤ) : flipLabel (flipLabel β) = β := by
  rcases β with ⟨t,m⟩
  simp [flipLabel]

private theorem orbit_neg {β b : ℤ × ℤ} (h : b ∈ orbit β) : -b ∈ orbit β := by
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp

private theorem orbit_flip {β b : ℤ × ℤ} (h : b ∈ orbit β) : flipLabel b ∈ orbit β := by
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp [flip_neg, flip_flip]

def referenceHarmonics (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) : Finset (ℤ × ℤ) :=
  harmonicsOf ProfileKey.azimuthOrder
    (ProfileField.givenJets (ShiftEnclosure.refC s) s.refMembers
      (ShiftEnclosure.referenceData s (shiftData s w))).model

/-- Close the harmonic representatives, the reference modes and the zero mode
under negation and the paper's flip. -/
def harmonics (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (insert (0, 0) (reps ∪ referenceHarmonics s w)).biUnion orbit

private theorem mem_harmonics_of_mem (s : ShiftEnclosure.Layout) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) {β : ℤ × ℤ} (h : β ∈ insert (0, 0) (reps ∪ referenceHarmonics s w)) :
    β ∈ harmonics s w reps :=
  Finset.mem_biUnion.mpr ⟨β, h, by simp [orbit]⟩

/-- All new fields use the same shift block as its parameters and reference
field. Bounds retain the supplied amplitude and supremum functions. -/
def withShapeValues (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.chart.parameters C nE nM) : CellLayerData s.chart.parameters C nE nM :=
  let d := ShiftEnclosure.withShiftData s (shiftData s w) D
  {d with
    azimuthOrder := ProfileKey.azimuthOrder
    cert := {d.cert with period := periodAt s w, weightFn := fun _ => d.cert.weight}
    givenLabels := referenceHarmonics s w
    bounds := fun q => { (D.bounds q) with harmonics := harmonics s w reps }}

/-- The strict tested frequency proves positivity of the period everywhere
in the decoded parameter domain. The weights and harmonics use the same data. -/
theorem shapeValuesFacts_of_witness (s : ShiftEnclosure.Layout) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData s.chart.parameters C nE nM) :
    ShapeValuesFacts (withShapeValues s w.val reps D) where
  period_pos := pass_period s w D.cert
  weight_pos := by
    change 0 < ShiftEnclosure.packedEntry (shiftData s w.val) 0 ScalarField.weight.column
    rw [← ShiftEnclosure.scalarData_value s]
    exact positive_of_scalar_witness (ShiftEnclosure.scalarWitness s (shiftWitness s w)) .weight (by decide)
  weight_const := fun _ => rfl
  harmonics_neg := by
    intro q _ β h
    change β ∈ harmonics s w.val reps at h
    change -β ∈ harmonics s w.val reps
    obtain ⟨b,hb,horbit⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨b,hb,orbit_neg horbit⟩
  harmonics_zero := fun _ _ => mem_harmonics_of_mem s w.val reps (Finset.mem_insert_self _ _)
  harmonics_flip := by
    intro q _ β h
    change β ∈ harmonics s w.val reps at h
    change flipLabel β ∈ harmonics s w.val reps
    obtain ⟨b,hb,horbit⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨b,hb,orbit_flip horbit⟩
  labels_in := fun _ _ _ h => mem_harmonics_of_mem s w.val reps
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))

end
end AlpogeBuckmaster.Translation.ShapeValues
