import Translation.AssemblyRowOwnership
import Translation.AssemblyRowTail
import Auxiliary.AssemblyRowWeights

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Breakdown.CertCell.Assembly
open Breakdown.CellCert.CellAnalysis (CellBox)
open scoped ComplexOrder
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {A : AssemblyEntry D R}

/-- Compute the unscaled row Gram entries from the coefficients of the same test fields
as the row instance. Off-label entries vanish. -/
def rowGramTable (A : AssemblyEntry D R) (K : Fin D.mesh.count)
    (i j : Fin (A.blocks K).rowCount) : ℂ :=
  let B := A.blocks K
  let l := B.rowLabel i
  if l = B.rowLabel j then
    ∑ c : Fin 3, CellPolynomials.polynomialPairing (D.mesh.box K)
      (D.rows.testField K l (B.rowTest j) c) (D.rows.testField K l (B.rowTest i) c)
  else 0

theorem rowGramTable_eq (mesh : IsCellMesh D.mesh) (K : Fin D.mesh.count)
    (i j : Fin (A.blocks K).rowCount) :
    rowGramTable A K i j = rowGram D K (A.blocks K) i j := by
  classical
  by_cases hl : (A.blocks K).rowLabel i = (A.blocks K).rowLabel j
  · simp only [rowGramTable, rowGram, hl, ite_true, testAt, Finset.mul_sum]
    simp_rw [CellPolynomials.polynomialPairing_eq _ (mesh.box_valid K)]
    symm
    apply MeasureTheory.integral_finsetSum
    intro c _
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply Continuous.continuousOn
    simp only [CellPoly.eval, CellBox.refR, CellBox.refZ]
    fun_prop
  · simp [rowGramTable, rowGram, hl]

/-- Test and leak weights divide the corresponding label blocks. The other
two contributions come from the resolved strain and velocity tail tests. -/
def weightRemainder (A : AssemblyEntry D R) (P : TailPolys A) (K : Fin D.mesh.count) :
    Tensor (CMat (A.blocks K).rowCount (A.blocks K).rowCount) :=
  fun o =>
    let i := o 0
    let j := o 1
    let B := A.blocks K
    let g := rowGramTable A K i j
    B.rowWeight i j - g / (D.rows.testWeight K (B.rowLabel i) : ℂ)
      - (∑ ι : D.mesh.resolved K, (↑(B.rowStrainCost ι.1)⁻¹ : ℂ) * P.gram K ι true i j)
      - (∑ ι : D.mesh.resolved K, (↑(B.rowVelCost ι.1)⁻¹ : ℂ) * P.gram K ι false i j)
      - g / (B.leakWeight (B.rowLabel i) : ℂ)

private theorem weightRemainder_eq (mesh : IsCellMesh D.mesh) {P : TailPolys A} (h : P.Matches)
    (K : Fin D.mesh.count) :
    Matrix.of (fun i j => weightRemainder A P K (pairCoord i j)) =
      (A.blocks K).rowWeight - rowBaseWeight D K (A.blocks K)
        - ∑ ι ∈ D.mesh.resolved K, (((A.blocks K).rowStrainCost ι)⁻¹ : ℂ) • tailGramPart D K (A.blocks K) true ι
        - ∑ ι ∈ D.mesh.resolved K, (((A.blocks K).rowVelCost ι)⁻¹ : ℂ) • tailGramPart D K (A.blocks K) false ι
        - leakGram D K (A.blocks K) := by
  ext i j
  have h₀ : (pairCoord i j) 0 = i := rfl
  have h₁ : (pairCoord i j) 1 = j := rfl
  simp only [Matrix.of_apply, weightRemainder, h₀, h₁, rowGramTable_eq mesh,
    TailPolys.gram_eq h mesh, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    rowBaseWeight, leakGram, scaledRowGram, Complex.ofReal_inv, Finset.sum_coe_sort_eq_attach]
  rw [Finset.sum_attach (D.mesh.resolved K) (fun ι =>
      ((A.blocks K).rowStrainCost ι : ℂ)⁻¹ * tailGramPart D K (A.blocks K) true ι i j),
    Finset.sum_attach (D.mesh.resolved K) (fun ι =>
      ((A.blocks K).rowVelCost ι : ℂ)⁻¹ * tailGramPart D K (A.blocks K) false ι i j)]

private def labelValues (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℝ) : Tensor (Vec (Fintype.card s)) :=
  fun o => f ((Fintype.equivFin s).symm (o 0)).val

private theorem labelValues_at (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℝ) (l : s) :
    labelValues s f (vecCoord (Fintype.equivFin s l)) = f l := by
  simp [labelValues, vecCoord]

/-- The factor width is supplied by the candidate. Width zero is permitted. -/
abbrev WeightFactors (A : AssemblyEntry D R) (rank : Fin D.mesh.count → ℕ) :=
  ∀ K, Tensor (CMat (rank K) (A.blocks K).rowCount)

/-- The finite checks use the paper's assembly rows, costs, and decoded test field coefficients. -/
structure RowChecks (A : AssemblyEntry D R) (P : TailPolys A)
    (F : WeightFactors A rank) : Prop where
  ownership : ∀ K, MatchesOwnership A K (Fintype.equivFin (TestedIndex D K)).symm
  scalars : ∀ K, ScalarChecks
    (labelValues (D.mesh.tested K) (A.blocks K).leakWeight)
    (labelValues (D.mesh.resolved K) (A.blocks K).rowStrainCost)
    (labelValues (D.mesh.resolved K) (A.blocks K).rowVelCost)
    (A.blocks K).rowKappaCost (R.kappaCost K)
  dominance : ∀ K, FactorChecks (weightRemainder A P K) (F K)

/-- Both denominators scale entire label blocks by strictly positive factors. -/
theorem rowBaseWeight_leakGram_posDef (inst : Instance.IsRowInstance D τ) {P : TailPolys A}
    {F : WeightFactors A rank} (checks : RowChecks A P F) (K : Fin D.mesh.count) :
    (rowBaseWeight D K (A.blocks K)).PosDef ∧ (leakGram D K (A.blocks K)).PosDef := by
  obtain ⟨f, matchRow⟩ :=
    exists_ownershipEquiv (Fintype.equivFin (TestedIndex D K)).symm (checks.ownership K)
  refine ⟨scaledRowGram_posDef inst f matchRow (inst.values.weight_pos K),
    scaledRowGram_posDef inst f matchRow ?_⟩
  intro ι hι
  have pos := (checks.scalars K).sound.1 (Fintype.equivFin (D.mesh.tested K) ⟨ι, hι⟩)
  rwa [labelValues_at] at pos

/-- The analytic input identifies the supplied tail polynomials on the cell,
while their Gram matrices and boundedness follow from the coefficients. -/
theorem rowConditions_of_checks (inst : Instance.IsRowInstance D τ)
    {P : TailPolys A} (tails : P.Matches) {F : WeightFactors A rank}
    (checks : RowChecks A P F) : RowConditions D R A := by
  classical
  have indexed K := exists_ownershipEquiv (Fintype.equivFin (TestedIndex D K)).symm (checks.ownership K)
  let f K := (indexed K).choose
  have matchRow K := (indexed K).choose_spec
  have hl K i : (A.blocks K).rowLabel i = (f K i).1.1 := congrArg Prod.fst (matchRow K i)
  have ht K i : (A.blocks K).rowTest i = (f K i).2.val := congrArg Prod.snd (matchRow K i)
  refine {
    mesh_valid := inst.values.mesh_valid
    label_tested := ?_
    test_range := ?_
    rows_injective := ?_
    rows_onto := ?_
    leak_weight_pos := ?_
    gram_pos := fun K => rowGram_posDef inst (f K) (matchRow K)
    kappa_cost_nonneg := fun K => (checks.scalars K).sound.2.2.1
    kappa_cell := fun K => (checks.scalars K).sound.2.2.2
    costs_pos := ?_
    weight_dominates := ?_
    tail_test_bounded := fun K i ι hι j => TailPolys.bounded tails K i ⟨ι, hι⟩ j }
  · intro K i
    rw [hl]
    exact (f K i).1.2
  · intro K i
    rw [hl, ht]
    exact (f K i).2.isLt
  · intro K i j hlij htij
    apply (f K).injective
    apply testedAddress_injective
    rw [← matchRow K i, ← matchRow K j]
    exact Prod.ext hlij htij
  · intro K ι hι j hj
    obtain ⟨i, hi⟩ := (f K).surjective ⟨⟨ι, hι⟩, ⟨j, hj⟩⟩
    refine ⟨i, ?_, ?_⟩
    · rw [hl, hi]
    · rw [ht, hi]
  · intro K ι hι
    have pos := (checks.scalars K).sound.1 (Fintype.equivFin (D.mesh.tested K) ⟨ι, hι⟩)
    rwa [labelValues_at] at pos
  · intro K ι hι
    have pos := (checks.scalars K).sound.2.1 (Fintype.equivFin (D.mesh.resolved K) ⟨ι, hι⟩)
    rwa [labelValues_at, labelValues_at] at pos
  · intro K
    have dom := (checks.dominance K).posSemidef
    rwa [weightRemainder_eq inst.values.mesh_valid tails] at dom

end
end AlpogeBuckmaster.Translation.AssemblyRows
