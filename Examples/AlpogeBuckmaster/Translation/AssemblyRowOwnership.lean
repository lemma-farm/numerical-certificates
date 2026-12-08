import Auxiliary.AssemblyRowOwnership
import Translation.RowInstance

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode Breakdown.CertCell Breakdown.CertCell.Assembly Matrix
open scoped ComplexOrder
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {A : AssemblyEntry D R} {K : Fin D.mesh.count}

/-- The local complex row indices include both tested labels of a conjugate pair. -/
abbrev TestedIndex (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) :=
  Σ ι : D.mesh.tested K, Fin (D.rows.testCount K ι.1)

def rowAddress (A : AssemblyEntry D R) (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount) :
    (ℤ × ℤ) × ℕ := ((A.blocks K).rowLabel i, (A.blocks K).rowTest i)

def testedAddress (t : TestedIndex D K) : (ℤ × ℤ) × ℕ := (t.1.1, t.2.val)

def ownershipKeys (f : Fin n → (ℤ × ℤ) × ℕ) : Tensor (Flags n) :=
  fun u => Encodable.encode (f (u 0))

/-- The expected key table enumerates the tested label/count pairs from the row instance. -/
abbrev MatchesOwnership (A : AssemblyEntry D R) (K : Fin D.mesh.count) (e : Fin tests ≃ TestedIndex D K) : Prop :=
  OwnershipChecks (ownershipKeys (rowAddress A K)) (ownershipKeys (testedAddress ∘ e))

private theorem ownership_match (f : Fin n → (ℤ × ℤ) × ℕ) (g : Fin m → (ℤ × ℤ) × ℕ)
    (i : Fin n) (j : Fin m) :
    ownershipKeys f (vecCoord i) = ownershipKeys g (vecCoord j) ↔ f i = g j := by
  change (Encodable.encode (f i) : ℤ) = (Encodable.encode (g j) : ℤ) ↔ _
  rw [Int.ofNat_inj, Encodable.encode_inj]

/-- The finite check yields the paper's ownership bijection without a row-order assumption. -/
theorem exists_ownershipEquiv (e : Fin tests ≃ TestedIndex D K) (h : MatchesOwnership A K e) :
    ∃ f : Fin (A.blocks K).rowCount ≃ TestedIndex D K,
      ∀ i, rowAddress A K i = testedAddress (f i) := by
  have rows (i : Fin (A.blocks K).rowCount) := (h.row i).exists
  let f i := (rows i).choose
  have matchRow (i : Fin (A.blocks K).rowCount) :=
    (ownership_match _ _ i (f i)).mp (rows i).choose_spec
  have bij : Function.Bijective f := by
    constructor
    · intro i j hEq
      have ji : ownershipKeys (rowAddress A K) (vecCoord j) =
          ownershipKeys (testedAddress ∘ e) (vecCoord (f i)) := by
        rw [hEq]
        exact (rows j).choose_spec
      exact (h.test (f i)).unique (rows i).choose_spec ji
    · intro t
      obtain ⟨i, hi⟩ := (h.test t).exists
      exact ⟨i, (h.row i).unique (rows i).choose_spec hi⟩
  exact ⟨(Equiv.ofBijective f bij).trans e, matchRow⟩

theorem testedAddress_injective : Function.Injective (testedAddress (D := D) (K := K)) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have hlabel : a = b := Subtype.ext (congrArg Prod.fst h)
  subst b
  have hindex : i = j := Fin.ext (congrArg Prod.snd h)
  subst j
  rfl

/-- Combine the row-instance test blocks in assembly order, with a positive scale per label. -/
theorem scaledRowGram_posDef (inst : Instance.IsRowInstance D τ)
    (f : Fin (A.blocks K).rowCount ≃ TestedIndex D K)
    (matchRow : ∀ i, rowAddress A K i = testedAddress (f i))
    {c : ℤ × ℤ → ℝ} (hc : ∀ ι ∈ D.mesh.tested K, 0 < c ι) :
    (scaledRowGram D K (A.blocks K) c).PosDef := by
  classical
  let block (ι : D.mesh.tested K) :=
    (c ι.1)⁻¹ • D.rows.testBlockMatrix D.mesh.box K ι.1
  have hblock (ι : D.mesh.tested K) : (block ι).PosDef :=
    (inst.values.block_posDef K ι.1 ι.2).smul (inv_pos.mpr (hc ι.1 ι.2))
  have hdiag : (Matrix.blockDiagonal' block).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · exact Matrix.isHermitian_blockDiagonal'_iff.mpr fun ι => (hblock ι).isHermitian
    · intro x hx
      have hx' : ∃ ι, (fun (i : Fin (D.rows.testCount K ι.1)) => x ⟨ι, i⟩) ≠ 0 := by
        by_contra! h
        apply hx
        funext i
        exact congrFun (h i.1) i.2
      let v (ι : D.mesh.tested K) (i : Fin (D.rows.testCount K ι.1)) := x ⟨ι, i⟩
      have hsum : star x ⬝ᵥ (Matrix.blockDiagonal' block) *ᵥ x =
          ∑ ι, star (v ι) ⬝ᵥ block ι *ᵥ v ι := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Pi.star_apply, v]
        apply Finset.sum_congr rfl
        intro ι hι
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        rw [Finset.sum_eq_single ι]
        · simp
        · intro j hj hne
          simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hne)]
        · simp
      rw [hsum]
      obtain ⟨ι, hι⟩ := hx'
      exact Finset.sum_pos' (fun j _ => (hblock j).posSemidef.dotProduct_mulVec_nonneg _)
        ⟨ι, Finset.mem_univ ι, (hblock ι).dotProduct_mulVec_pos hι⟩
  convert hdiag.submatrix f.injective using 1
  ext i j
  have hl (i) : (A.blocks K).rowLabel i = (f i).1.1 := congrArg Prod.fst (matchRow i)
  have ht (i) : (A.blocks K).rowTest i = (f i).2.val := congrArg Prod.snd (matchRow i)
  rw [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply, scaledRowGram, rowGram, hl, hl, ht, ht]
  by_cases h : (f i).1 = (f j).1
  · have hv : (f i).1.1 = (f j).1.1 := congrArg Subtype.val h
    rw [dite_eq_left h, ite_eq_left hv]
    have hcast : (cast (congrArg (fun ι : D.mesh.tested K => Fin (D.rows.testCount K ι.1)) h.symm)
        (f j).2).val = (f j).2.val := by
      generalize (f i).1 = a at h ⊢
      generalize (f j) = b at h ⊢
      subst a
      rfl
    dsimp only [block]
    rw [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul]
    simp only [RowValues.testBlockMatrix, testAt, hcast]
  · rw [dite_eq_right h, ite_eq_right (fun eq => h (Subtype.ext eq)), zero_div]

theorem rowGram_posDef (inst : Instance.IsRowInstance D τ)
    (f : Fin (A.blocks K).rowCount ≃ TestedIndex D K)
    (matchRow : ∀ i, rowAddress A K i = testedAddress (f i)) :
    (rowGram D K (A.blocks K)).PosDef := by
  have h := scaledRowGram_posDef inst f matchRow (c := fun _ => 1) (fun _ _ => zero_lt_one)
  have eq : scaledRowGram D K (A.blocks K) (fun _ => 1) = rowGram D K (A.blocks K) := by
    ext i j
    simp [scaledRowGram]
  rwa [eq] at h

end
end AlpogeBuckmaster.Translation.AssemblyRows
