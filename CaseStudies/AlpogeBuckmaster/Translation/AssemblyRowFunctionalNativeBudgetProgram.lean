import Translation.AssemblyRowFunctionalNativeBudgetArithmetic
import Translation.AssemblyGammaNativeCertificate

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates RealNode
open Breakdown.CertCell Assembly CellCalculus
open CellReductionCredit (ScalarMap scalarAt constant constant_eval)
open CellReductionPivot (Arithmetic binary binary_eval)
open private marginTable memberMargin groupCoverMargin from Translation.AssemblyRowFunctionalBudgets
noncomputable section

local infixl:65 " +ₘ " => binary Arithmetic.add
local infixl:65 " -ₘ " => binary Arithmetic.sub
local infixl:70 " *ₘ " => binary Arithmetic.mul

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D}
  (A : AssemblyEntry D R) (Q : CouplingEntries D R)
  (s : RowBudgetOperands P D.mesh.count)

private def constantCheck (p : Prop) [Decidable p] : ScalarMap P :=
  constant (if p then 1 else 0)

private theorem constantCheck_at (p : Prop) [Decidable p] (w : Tensor P) :
    scalarAt (constantCheck p : ScalarMap P) w = memberMargin p := by
  by_cases hp : p <;> simp [constantCheck, memberMargin, hp]

open Classical in
/-- Assemble the exact weak charges on the finite row, leak and band axes. -/
def weakBudgetMap : RowWeakIndex A → ScalarMap P
  | ⟨K, .actuator, i⟩ =>
    ![s.cell K 3, s.cell K 1 -ₘ s.cell K 2 *ₘ s.cell K 3] i
  | ⟨K, .leak, (ι, b)⟩ =>
    let gs := (Finset.univ.filter fun j => ι.1 ∈ (Q.potential K).rowPartners j).toList.map Fin.val
    let h := decide (∃ ι₀ ∈ D.mesh.tested K, ι₀ - ι.1 ∈ (Q.potential K).harmonicLabels)
    s.mode K ι.1 (if b then 1 else 0) -ₘ leakDemandView s K gs h (!b)
  | ⟨K, .strainPair, ι⟩ => s.leaf K ι.1 0 -ₘ s.pairSlack K ι.1
  | ⟨K, .leakWeight, ι⟩ =>
    let low := decide ((R.long K).IsLowLabel ι.1)
    let act := decide (ι.1 ∈ (A.blocks K).actuatorRows)
    constant 1 -ₘ leakBudgetView s K ι.1 low (decide (labelTime ι.1 ≠ 0)) act
      (activeGroups (Q.potential K) ι.1).card
  | ⟨K, .box, (ι, b)⟩ =>
    let demand := rowDemandView s K (decide ((R.long K).IsLowLabel ι.1)) (!b)
    let time := if b && decide (ι.1 ∈ D.mesh.tested K)
      then periodDemandView s K ι.1 (labelTime ι.1) else constant 0
    s.leaf K ι.1 (if b then 2 else 1) -ₘ (demand +ₘ time)
  | ⟨K, .band, (ι, b)⟩ =>
    s.mode K ι.1 (if b then 12 else 11) -ₘ
      rowDemandView s K (decide ((R.long K).IsLowLabel ι.1)) (!b)

open Classical in
/-- Positivity and static coverage use the same finite mode and group codes. -/
def strictBudgetMap : RowStrictIndex Q → ScalarMap P
  | ⟨K, .costs, i⟩ => s.cell K (![2,4,5,6,7] i)
  | ⟨K, .pairSlack, ι⟩ => s.pairSlack K ι.1
  | ⟨K, .frequency, ι⟩ => s.mode K ι.1 10
  | ⟨K, .partners, ⟨_, ι⟩⟩ => constantCheck (ι.1 ∈ (A.blocks K).leakModes)
  | ⟨K, .harmonic, (ι, α)⟩ => constantCheck
      (ι.1 - α.1 ∈ D.mesh.resolved K ∨ ι.1 - α.1 ∈ D.mesh.band K ∨
        ∃ g, ι.1 - α.1 ∈ (Q.potential K).rowPartners g ∧ α.1 ∈ (Q.potential K).groupHarmonics g)
  | ⟨K, .sources, ι⟩ => constantCheck (ι.1 ∈ (A.blocks K).leakModes)

variable (w : Tensor P)

private theorem mode_at (h : s.Matches w A Q) (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    scalarAt (s.mode K ι 0) w = (A.blocks K).leakCurl ι ∧
    scalarAt (s.mode K ι 1) w = (A.blocks K).leakVel ι ∧
    scalarAt (s.mode K ι 10) w = (A.blocks K).freqCost ι ∧
    scalarAt (s.mode K ι 11) w = (A.blocks K).bandCurlAllowance ι ∧
    scalarAt (s.mode K ι 12) w = (A.blocks K).bandVelAllowance ι :=
  ⟨h.mode K ι 0, h.mode K ι 1, h.mode K ι 3, h.mode K ι 4, h.mode K ι 5⟩

theorem weakBudgetMap_at (h : s.Matches w A Q) (i : RowWeakIndex A) :
    scalarAt (weakBudgetMap A Q s i) w = rowWeakResiduals A Q i := by
  classical
  rcases i with ⟨K, kind, i⟩
  cases kind
  · fin_cases i <;> simp [weakBudgetMap, rowWeakResiduals, h.cell, Arithmetic.scalar]
  · rcases i with ⟨ι,b⟩
    rcases mode_at A Q s w h K ι.1 with ⟨m0,m1,-,-,-⟩
    cases b <;>
      simp only [weakBudgetMap, rowWeakResiduals, binary_eval, Arithmetic.scalar, m0, m1,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      rw [leakDemandView_eval s w h] <;> rfl
  · simp [weakBudgetMap, rowWeakResiduals, h.leaf, h.pairSlack, Arithmetic.scalar]
  · simp only [weakBudgetMap, rowWeakResiduals, binary_eval, Arithmetic.scalar]
    rw [leakBudgetView_eval s w h, constant_eval]
    norm_num
  · rcases i with ⟨ι,b⟩
    cases b <;> by_cases tested : ι.1 ∈ D.mesh.tested K <;>
      simp [weakBudgetMap, rowWeakResiduals, velocityBoxDemand, tested, rowDemandView_eval s w h,
        periodDemandView_eval s w h, h.leaf, Arithmetic.scalar]
  · rcases i with ⟨ι,b⟩
    rcases mode_at A Q s w h K ι.1 with ⟨-,-,-,m11,m12⟩
    cases b <;> simp [weakBudgetMap, rowWeakResiduals, Arithmetic.scalar,
      rowDemandView_eval s w h, m11, m12]

theorem strictBudgetMap_at (h : s.Matches w A Q) (i : RowStrictIndex Q) :
    scalarAt (strictBudgetMap A Q s i) w = rowStrictResiduals A Q i := by
  classical
  rcases i with ⟨K, kind, i⟩
  cases kind
  · fin_cases i <;> simp [strictBudgetMap, rowStrictResiduals, h.cell]
  · exact h.pairSlack K i.1
  · exact (mode_at A Q s w h K i.1).2.2.1
  · rcases i with ⟨g, ι⟩
    exact constantCheck_at _ w
  · rcases i with ⟨ι, α⟩
    exact constantCheck_at _ w
  · exact constantCheck_at _ w

private def packBudget {I : Type} [Fintype I] (f : I → ScalarMap P) :
    TreeCandidate.Program.Values P (Vec (Fintype.card I)) :=
  TreeGaugePhysical.stackScalars (fun i => f ((Fintype.equivFin I).symm i))

private theorem packBudget_at {I : Type} [Fintype I] (f : I → ScalarMap P)
    (v : I → ℝ) (h : ∀ i, scalarAt (f i) w = v i) :
    TreeCandidate.Program.read (packBudget f) w = marginTable v := by
  funext o
  let i : Fin (Fintype.card I) := o 0
  have eta : vecCoord i = o := by
    funext j
    exact Fin.cases rfl (fun j => j.elim0) j
  rw [← eta]
  change TreeCandidate.Program.read (TreeGaugePhysical.stackScalars
    (fun j : Fin (Fintype.card I) => f ((Fintype.equivFin I).symm j))) w (vecCoord i) = _
  exact (TreeGaugePhysical.stackScalars_read _ _ i).trans (h _)

open AssemblyGamma.NativeCertificate in
/-- Exactly the two tables checked by the finite row-budget compiler. -/
def budgetProgram : Certificate P (Tests 0) :=
  certificate [weakTable (packBudget (weakBudgetMap A Q s)), positive (packBudget (strictBudgetMap A Q s))]

open AssemblyGamma.NativeCertificate in
theorem budgetProgram_sound (h : s.Matches w A Q)
    (passWeak : Tested (weakTable (width := 0) (packBudget (weakBudgetMap A Q s))) w)
    (passStrict : Tested (positive (width := 0) (packBudget (strictBudgetMap A Q s))) w) :
    NativeRowBudgetChecks A Q := by
  have weak := weakTable_sound _ w passWeak
  have strict := positive_sound _ w passStrict
  rw [packBudget_at w _ _ (weakBudgetMap_at A Q s w h)] at weak
  rw [packBudget_at w _ _ (strictBudgetMap_at A Q s w h)] at strict
  exact ⟨weak, strict .nil trivial⟩

open AssemblyGamma.NativeCertificate in
theorem budgetProgram_of_witness (v : (budgetProgram A Q s).witness)
    (h : s.Matches v.val A Q) : NativeRowBudgetChecks A Q := by
  apply budgetProgram_sound A Q s v.val h
  · exact tested_of_witness _ v (by simp)
  · exact tested_of_witness _ v (by simp)

end
end AlpogeBuckmaster.Translation.AssemblyRows
