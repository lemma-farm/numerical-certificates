import Auxiliary.CreditPatchGeometry
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode Breakdown.CertCell
noncomputable section

/-- The geometric and charge fields of the paper's planar credit condition. -/
structure GeometryFacts (P : Bridge.CreditPatch) : Prop where
  inner_pos : 0 < P.inner
  inner_lt_outer : P.inner < P.outer
  height_pos : 0 < P.height
  charge_measurable : Measurable P.charge
  charge_lower_pos : 0 < P.chargeLower
  charge_between : ∀ p, P.chargeLower ≤ P.charge p ∧ P.charge p ≤ P.chargeUpper
  segments : ∀ s, Bridge.IsPlaneSegment (P.segment s)
  segments_cover : ∀ r, P.inner ≤ r → r ≤ P.outer →
    ∃ s, (P.segment s).lower ≤ r ∧ r ≤ (P.segment s).upper
  segments_disjoint : ∀ s t, s ≠ t →
    (P.segment s).upper ≤ (P.segment t).lower ∨ (P.segment t).upper ≤ (P.segment s).lower
  segments_inside : ∀ s, P.inner ≤ (P.segment s).lower ∧ (P.segment s).upper ≤ P.outer

private theorem consecutive_cover (knots : Fin (n+1) → ℝ) (count : 0 < n) {r : ℝ}
    (lo : knots 0 ≤ r) (hi : r ≤ knots (Fin.last n)) :
    ∃ s : Fin n, knots s.castSucc ≤ r ∧ r ≤ knots s.succ := by
  induction n with
  | zero => omega
  | succ n ih =>
    let i := Fin.last n
    by_cases h : knots i.castSucc ≤ r
    · exact ⟨i, h, hi⟩
    · have hn : 0 < n := by
        by_contra! zero
        have iz : i.castSucc = 0 := Fin.ext (by simp [i, Nat.eq_zero_of_le_zero zero])
        exact h (iz.symm ▸ lo)
      obtain ⟨j, hlow, hhigh⟩ := ih (fun j => knots j.castSucc) hn lo (le_of_not_ge h)
      exact ⟨j.castSucc, hlow, hhigh⟩

/-- Certify the segment geometry of an existing patch using its checked knot table. -/
theorem geometry_of_matches (P : Bridge.CreditPatch) (knots : Tensor (Vec (P.segmentCount+1)))
    (checks : GeometryChecks knots P.height P.chargeLower)
    (ends : P.inner = knots (vecCoord 0) ∧ P.outer = knots (vecCoord (Fin.last P.segmentCount)))
    (segments : ∀ s, (P.segment s).lower = knots (vecCoord s.castSucc) ∧
      (P.segment s).upper = knots (vecCoord s.succ))
    (segmentHeight : ∀ s, 0 < (P.segment s).height)
    (continuousTests : ∀ s i, Continuous ((P.segment s).test i))
    (chargeMeasurable : Measurable P.charge)
    (chargeBounds : ∀ p, P.chargeLower ≤ P.charge p ∧ P.charge p ≤ P.chargeUpper) :
    GeometryFacts P := by
  obtain ⟨inner, width, height, charge, mono⟩ := geometryChecks_values knots checks
  change StrictMono (fun i => knots (vecCoord i)) at mono
  have first (s : Fin P.segmentCount) : P.inner ≤ (P.segment s).lower := by
    rw [ends.1, (segments s).1]
    exact mono.monotone (Fin.zero_le _)
  have last (s : Fin P.segmentCount) : (P.segment s).upper ≤ P.outer := by
    rw [ends.2, (segments s).2]
    exact mono.monotone (Fin.le_last _)
  have count : 0 < P.segmentCount := by
    by_contra! zero
    have same : (0 : Fin (P.segmentCount+1)) = Fin.last P.segmentCount :=
      Fin.ext (by simp [Nat.eq_zero_of_le_zero zero])
    exact width.ne (congrArg (fun j => knots (vecCoord j)) same)
  refine ⟨ends.1 ▸ inner, ?_, height, chargeMeasurable, charge, chargeBounds, ?_, ?_, ?_,
    fun s => ⟨first s, last s⟩⟩
  · simpa only [ends] using width
  · intro s
    have segmentWidth : (P.segment s).lower < (P.segment s).upper := by
      rw [(segments s).1, (segments s).2]
      exact mono s.castSucc_lt_succ
    exact ⟨inner.trans_le (ends.1 ▸ first s), segmentWidth, segmentHeight s, continuousTests s⟩
  · intro r lo hi
    have left : knots (vecCoord 0) ≤ r := by simpa only [ends.1] using lo
    have right : r ≤ knots (vecCoord (Fin.last P.segmentCount)) := by simpa only [ends.2] using hi
    obtain ⟨s, hlow, hhigh⟩ := consecutive_cover (fun i => knots (vecCoord i)) count
      left right
    refine ⟨s, ?_, ?_⟩
    · simpa only [(segments s).1] using hlow
    · simpa only [(segments s).2] using hhigh
  · intro s t different
    have apart (s t : Fin P.segmentCount) (h : s < t) : (P.segment s).upper ≤ (P.segment t).lower := by
      rw [(segments s).2, (segments t).1]
      apply mono.monotone
      change s.val + 1 ≤ t.val
      exact Nat.succ_le_of_lt h
    rcases lt_or_gt_of_ne different with h | h
    · exact Or.inl (apart s t h)
    · exact Or.inr (apart t s h)

/-- Decode consecutive radial segments and one constant positive charge. -/
def withGeometry (P : Bridge.CreditPatch) (knots : Tensor (Vec (P.segmentCount+1)))
    (height charge : ℝ) : Bridge.CreditPatch :=
  { P with
    inner := knots (vecCoord 0)
    outer := knots (vecCoord (Fin.last P.segmentCount))
    height := height
    charge := fun _ => charge
    chargeLower := charge
    chargeUpper := charge
    segment := fun s => { P.segment s with
      lower := knots (vecCoord s.castSucc)
      upper := knots (vecCoord s.succ)
      height := height } }

theorem geometry_of_checks (P : Bridge.CreditPatch) (knots : Tensor (Vec (P.segmentCount+1)))
    {height charge : ℝ} (checks : GeometryChecks knots height charge)
    (continuousTests : ∀ s i, Continuous ((P.segment s).test i)) :
    GeometryFacts (withGeometry P knots height charge) :=
  geometry_of_matches _ knots checks ⟨rfl, rfl⟩ (fun _ => ⟨rfl, rfl⟩)
    (fun _ => (geometryChecks_values knots checks).2.2.1) continuousTests measurable_const
    (fun _ => ⟨le_rfl, le_rfl⟩)

/-- Read the segment tests from finite monomial rows in the physical radius. -/
def withSegmentTestTables (P : Bridge.CreditPatch) (degree : Nat)
    (coeff : ∀ s, Tensor (Mat (P.segment s).testCount degree)) : Bridge.CreditPatch :=
  { P with segment := fun s => { P.segment s with
    test := fun i r => ∑ k : Fin degree, coeff s (pairCoord i k) * r^k.val } }

theorem segmentTests_continuous (P : Bridge.CreditPatch) (degree : Nat)
    (coeff : ∀ s, Tensor (Mat (P.segment s).testCount degree)) (s : Fin P.segmentCount)
    (i : Fin (P.segment s).testCount) :
    Continuous (((withSegmentTestTables P degree coeff).segment s).test i) := by
  change Continuous (fun r : ℝ => ∑ k : Fin degree, coeff s (pairCoord i k) * r^k.val)
  fun_prop

/-- The side trace table reads the same polynomial rows using the patch's `dataOf` index. -/
def segmentTraceTable (P : Bridge.CreditPatch) (degree : Nat)
    (coeff : ∀ s, Tensor (Mat (P.segment s).testCount degree)) : Tensor (Mat P.dataCount degree) :=
  fun o =>
    let side := P.dataOf (o 0)
    coeff side.1 (pairCoord side.2 (o 1))

theorem segmentTraceTable_eval (P : Bridge.CreditPatch) (degree : Nat)
    (coeff : ∀ s, Tensor (Mat (P.segment s).testCount degree)) (d : Fin P.dataCount) (r : ℝ) :
    let Q := withSegmentTestTables P degree coeff
    (Q.segment (Q.dataOf d).1).test (Q.dataOf d).2 r =
      ∑ k : Fin degree, segmentTraceTable P degree coeff (pairCoord d k) * r^k.val :=
  rfl

end
end AlpogeBuckmaster.Translation.CreditPatch
