import Auxiliary.TreeRelationRows
import Translation.CellBasis

namespace AlpogeBuckmaster.Translation.TreeRelationRows
open NumericalCertificates EnergyLeaf Polynomial
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula Breakdown.CellCert.Reduction
noncomputable section

theorem Input.matches_of_checked {L : CellLayout} (t : Input L)
    (hK : IsCellBox L.box) (hs : ∀ s, IsFaceSegment (L.segment s))
    (hB : L.bases = canonicalBases L.box)
    (hf : ∀ s, (L.segment s).testCoef = CellCalculusLayout.intervalCoef (L.segment s).lo (L.segment s).hi)
    (hr : CellBasis.Checked t.volume.radial (if L.box.r₁ = 0 then 1 else 0) L.box.r₁ L.box.r₂)
    (hz : CellBasis.Checked t.volume.height 0 L.box.z₁ L.box.z₂)
    (hface : ∀ s, CellBasis.Checked (t.face s) 0 (L.segment s).lo (L.segment s).hi) :
    t.Matches := by
  constructor
  · rw [hB]
    exact CellBasis.matches_canonical t.volume L.box hK hr hz
  · intro s d i _
    have h := CellBasis.rowPoly_canonical (hs s).lo_lt_hi (fun x _ => by simp) (hface s) d
    rw [show (fun x : ℝ => x ^ (0 : ℕ)) = fun _ => 1 from funext fun x => pow_zero x] at h
    rw [hf s]
    simpa only [CellBasis.rowPoly_coeff, dite_eq_left i.isLt, CellCalculusLayout.intervalCoef] using
      congrArg (fun P : Polynomial ℝ => P.coeff i) h

/-- Read the relation matrix from the finite volume and face coefficient tables. -/
def finiteRelationRow (L : CellLayout) (t : Input L) : L.RelIndex → L.Datum → ℂ :=
  Sum.elim (fun ρ => if ρ.2.2.1.val = 0 then 0 else
      L.velocityAt ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2 -
        ∑ i ∈ Finset.range (L.degCoef + 1),
          ((radialStiff t ρ.2.2.1 i / radialEigen L.box ρ.2.2.1 : ℝ) : ℂ) •
            L.strainAt ρ.1 ρ.2.1 0 i ρ.2.2.2)
  (Sum.elim (fun ρ => if ρ.2.2.2.val = 0 then 0 else
      L.velocityAt ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2 -
        ∑ i ∈ Finset.range (L.degCoef + 1),
          ((heightStiff t ρ.2.2.2 i / heightEigen L.box ρ.2.2.2 : ℝ) : ℂ) •
            L.strainAt ρ.1 ρ.2.1 2 ρ.2.2.1 i)
  (Sum.elim (fun ρ =>
      ∑ i ∈ Finset.range (L.degCoef + 1), (radialShift t i ρ.2.2.1 : ℂ) •
          L.strainAt ρ.1 ρ.2.1 1 i ρ.2.2.2
        - L.turnRow ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2)
  (Sum.elim (fun ρ => ∑ a : Fin 3, L.strainAt ρ.1 a a ρ.2.1 ρ.2.2)
  (Sum.elim (fun ρ => match L.zeroMode with
      | none => 0
      | some n0 => L.strainAt n0 2 1 ρ.1 ρ.2)
  (Sum.elim (fun ρ => if L.box.r₁ = 0 ∧ ρ.2.2.2.val = L.degCoef then 0 else
      let p := radialBetaPoly L ρ.2.2.2
      ((p.eval L.box.r₂ : ℝ) : ℂ) • L.extraAt ρ.1 1 ρ.2.1 ρ.2.2.1
        - ((p.eval L.box.r₁ : ℝ) : ℂ) • L.extraAt ρ.1 0 ρ.2.1 ρ.2.2.1
        - ∑ j ∈ Finset.range L.degCoef,
            (radialProductMoment t p.derivative j : ℂ) • L.velocityAt ρ.1 ρ.2.1 j ρ.2.2.1
        - ∑ j ∈ Finset.range (L.degCoef + 1),
            (radialProductMoment t p j : ℂ) • L.strainAt ρ.1 ρ.2.1 0 j ρ.2.2.1)
  (Sum.elim (fun ρ =>
      let p : Polynomial ℝ := X ^ (ρ.2.2.2 : ℕ)
      ((p.eval L.box.z₂ : ℝ) : ℂ) • L.extraAt ρ.1 3 ρ.2.1 ρ.2.2.1
        - ((p.eval L.box.z₁ : ℝ) : ℂ) • L.extraAt ρ.1 2 ρ.2.1 ρ.2.2.1
        - ∑ l ∈ Finset.range L.degCoef,
            (heightProductMoment t p.derivative l : ℂ) • L.velocityAt ρ.1 ρ.2.1 ρ.2.2.1 l
        - ∑ l ∈ Finset.range (L.degCoef + 1),
            (heightProductMoment t p l : ℂ) • L.strainAt ρ.1 ρ.2.1 2 ρ.2.2.1 l)
  (Sum.elim (fun ρ => match L.zeroMode with
      | none => 0
      | some n0 => if L.box.r₁ ≠ 0 then 0 else
          let p : Polynomial ℝ := X * X ^ (ρ.2.2 : ℕ)
          ((p.eval L.box.r₂ : ℝ) : ℂ) • L.extraAt n0 1 (if ρ.1 = 0 then 0 else 1) ρ.2.1
            - ∑ j ∈ Finset.range (L.degCoef + 1),
                (radialProductMoment t (X * p.derivative) j : ℂ) •
                  (if ρ.1 = 0 then L.strainAt n0 1 1 j ρ.2.1 else -L.strainAt n0 0 1 j ρ.2.1)
            - ∑ j ∈ Finset.range (L.degCoef + 1),
                (radialProductMoment t p j : ℂ) • L.strainAt n0 (if ρ.1 = 0 then 0 else 1) 0 j ρ.2.1)
  (Sum.elim (fun s => match L.zeroMode with
      | none => 0
      | some n0 =>
        if (L.segment s).radial then
          (((L.segment s).level / testCoef t s 0 0 : ℝ) : ℂ) •
              (if h : 0 < L.degSide + 2 then L.unitAt (CellDatum.sideVelocity n0 s 0 ⟨0, h⟩) else 0)
            + L.streamAt (L.segEnd s 1) - L.streamAt (L.segEnd s 0)
        else
          ((1 / testCoef t s 1 1 : ℝ) : ℂ) •
              (L.unitAt (CellDatum.sideVelocity n0 s 2 ⟨1, by omega⟩)
                - ((testCoef t s 1 0 / testCoef t s 0 0 : ℝ) : ℂ) •
                    L.unitAt (CellDatum.sideVelocity n0 s 2 ⟨0, by omega⟩))
            - L.streamAt (L.segEnd s 1) + L.streamAt (L.segEnd s 0))
  (fun ρ => if ¬ (ρ.2.1.val = 0 ∧ L.box.r₁ = 0) ∧ (if ρ.2.1.val < 2 then ρ.2.2.2.val ≤ L.degSide
        else if L.box.r₁ = 0 then ρ.2.2.2.val ≤ L.degSide else ρ.2.2.2.val ≤ L.degSide + 1) then
      L.extraAt ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2 -
        ∑ s ∈ L.sideSegments ρ.2.1, ∑ d' : Fin (L.degSide + 2),
          (segmentTestPair t s ρ.2.1 ρ.2.2.2 d' : ℂ) •
            L.unitAt (CellDatum.sideVelocity ρ.1 s ρ.2.2.1 d')
    else 0)))))))))

private theorem sum_of_entries {L : CellLayout} {F G : ℕ → ℝ} {M : ℕ}
    {S : ℕ → L.Datum → ℂ} (h : ∀ i < M, F i = G i) :
    (∑ i ∈ Finset.range M, (F i : ℂ) • S i) =
      ∑ i ∈ Finset.range M, (G i : ℂ) • S i :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-- The finite row evaluator recovers every relation of the same layout. -/
theorem finiteRelationRow_eq (L : CellLayout) (t : Input L) (hK : IsCellBox L.box)
    (hs : ∀ s, IsFaceSegment (L.segment s)) (ht : t.Matches) :
    finiteRelationRow L t = L.relationRow := by
  funext ρ
  rcases ρ with ρ | ρ | ρ | ρ | ρ | ρ | ρ | ρ | s | ρ
  all_goals simp only [finiteRelationRow, CellLayout.relationRow, Sum.elim_inl, Sum.elim_inr]
  · split_ifs <;> try rfl
    refine congrArg₂ (· - ·) rfl ?_
    apply sum_of_entries
    intro i hi
    rw [radialStiff_eq t hK ht (Nat.lt_succ_of_lt ρ.2.2.1.isLt) hi]
  · split_ifs <;> try rfl
    refine congrArg₂ (· - ·) rfl ?_
    apply sum_of_entries
    intro i hi
    rw [heightStiff_eq t hK ht (Nat.lt_succ_of_lt ρ.2.2.2.isLt) hi]
  · refine congrArg₂ (· - ·) ?_ rfl
    apply sum_of_entries
    intro i hi
    exact radialShift_eq t hK ht hi (Nat.lt_succ_of_lt ρ.2.2.1.isLt)
  · rfl
  · split_ifs <;> try rfl
    simp only [radialBetaPoly_eval]
    apply congrArg₂ (· - ·)
    · refine congrArg₂ (· - ·) rfl ?_
      apply sum_of_entries
      intro i hi
      rw [radialProductMoment_eq t hK ht _ (Nat.lt_succ_of_lt hi)]
      simp only [derivative_eval_of (radialBetaPoly_eval ρ.2.2.2)]
    · apply sum_of_entries
      intro i hi
      rw [radialProductMoment_eq t hK ht _ hi]
      simp only [radialBetaPoly_eval]
  · simp only [eval_pow, eval_X]
    apply congrArg₂ (· - ·)
    · refine congrArg₂ (· - ·) rfl ?_
      apply sum_of_entries
      intro i hi
      rw [heightProductMoment_eq t hK ht _ (Nat.lt_succ_of_lt hi)]
      simp only [derivative_eval_of (fun x => by simp : ∀ x : ℝ,
        (X ^ (ρ.2.2.2 : ℕ) : Polynomial ℝ).eval x = x ^ (ρ.2.2.2 : ℕ))]
    · apply sum_of_entries
      intro i hi
      rw [heightProductMoment_eq t hK ht _ hi]
      simp only [eval_pow, eval_X]
  · cases L.zeroMode
    · rfl
    by_cases offAxis : L.box.r₁ ≠ 0
    · simp only [ite_eq_left offAxis]
    simp only [ite_eq_right offAxis]
    simp only [eval_mul, eval_pow, eval_X]
    apply congrArg₂ (· - ·)
    · refine congrArg₂ (· - ·) rfl ?_
      apply sum_of_entries
      intro i hi
      rw [radialProductMoment_eq t hK ht _ hi]
      simp only [eval_mul, eval_X, derivative_eval_of (fun x => by simp : ∀ x : ℝ,
        (X * X ^ (ρ.2.2 : ℕ) : Polynomial ℝ).eval x = x * x ^ (ρ.2.2 : ℕ))]
    · apply sum_of_entries
      intro i hi
      rw [radialProductMoment_eq t hK ht _ hi]
      simp only [eval_mul, eval_pow, eval_X]
  · simp only [testCoef_eq t ht s (d := 0) (i := 0) (by omega) le_rfl,
      testCoef_eq t ht s (d := 1) (i := 0) (by omega) (by omega),
      testCoef_eq t ht s (d := 1) (i := 1) (by omega) le_rfl]
    rfl
  · by_cases enabled : ¬ (ρ.2.1.val = 0 ∧ L.box.r₁ = 0) ∧
        (if ρ.2.1.val < 2 then ρ.2.2.2.val ≤ L.degSide else
          if L.box.r₁ = 0 then ρ.2.2.2.val ≤ L.degSide else ρ.2.2.2.val ≤ L.degSide + 1)
    · simp only [ite_eq_left enabled]
      refine congrArg₂ (· - ·) rfl ?_
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro k _
      rw [segmentTestPair_eq t ht (hs s)]
    · simp only [ite_eq_right enabled]

end
end AlpogeBuckmaster.Translation.TreeRelationRows
