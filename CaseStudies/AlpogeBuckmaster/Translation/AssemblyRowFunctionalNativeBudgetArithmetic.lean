import Translation.AssemblyRowFunctionalNativeBudgetOperands

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates RealNode
open Breakdown.CertCell Assembly CellCalculus
open CellReductionCredit (ScalarMap scalarAt constant constant_eval)
open CellReductionPivot
noncomputable section

local infixl:65 " +ₘ " => binary Arithmetic.add
local infixl:65 " -ₘ " => binary Arithmetic.sub
local infixl:70 " *ₘ " => binary Arithmetic.mul
local infixl:70 " /ₘ " => binary Arithmetic.div

section

variable (s : RowBudgetOperands P count) (K : Fin count) (ι : ℤ × ℤ)

def rowCostView (low : Bool) : ScalarMap P :=
  s.cell K (if low then 6 else 7)

def sourceCostView (low : Bool) : ScalarMap P :=
  if low then s.cell K 7 else s.cell K 6 +ₘ s.cell K 7

def rowErrorView (curl : Bool) : ScalarMap P :=
  power (s.errors K (if curl then 0 else 2) +ₘ s.errors K (if curl then 1 else 3)) 2

def rowDemandView (low curl : Bool) : ScalarMap P :=
  constant 2 *ₘ s.cell K 4 *ₘ rowErrorView s K curl +ₘ
   constant 2 *ₘ sourceCostView s K low *ₘ power (s.long K (!curl)) 2

def periodDemandView (time : ℤ) : ScalarMap P :=
  s.mode K ι 10 *ₘ power (constant 2 *ₘ s.pi *ₘ constant time *ₘ s.errors K 4) 2

def leakDemandView (partners : List ℕ) (hasHarmonic curl : Bool) : ScalarMap P :=
  constant 2 *ₘ s.cell K 5 *ₘ finiteSum (partners.map fun g => power (s.group K g (!curl)) 2) +ₘ
    if hasHarmonic then
      constant 2 *ₘ s.cell K 4 *ₘ rowErrorView s K curl +ₘ
        constant 2 *ₘ (s.cell K 6 +ₘ s.cell K 7) *ₘ power (s.long K (!curl)) 2
    else constant 0

/-- The DSL division is total. This term gates the long-mode reciprocal by the
actual presence of either long-mode error. -/
def longActivityView : ScalarMap P :=
  let a := s.long K false
  let b := s.long K true
  constant 1 -ₘ ((constant 1 -ₘ a /ₘ a) *ₘ (constant 1 -ₘ b /ₘ b))

def leakBudgetView (low activeTime activeActuator : Bool) (groups : ℕ) : ScalarMap P :=
  s.mode K ι 9 *ₘ
    (constant 1 /ₘ s.cell K 4 +ₘ (if activeTime then constant 1 /ₘ s.mode K ι 10 else constant 0) +ₘ
      constant groups /ₘ s.cell K 5 +ₘ longActivityView s K /ₘ rowCostView s K low +ₘ
      if activeActuator then constant 1 /ₘ s.cell K 2 else constant 0)

end

private theorem longActivityView_eval (a b : ℝ) :
    1 - ((1 - a / a) * (1 - b / b)) = if a = 0 ∧ b = 0 then 0 else 1 := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D}
  {A : AssemblyEntry D R} {Q : CouplingEntries D R}
  (s : RowBudgetOperands P D.mesh.count) (w : Tensor P)
  (h : s.Matches w A Q) (K : Fin D.mesh.count) (ι : ℤ × ℤ)

include h

open Classical in
theorem rowDemandView_eval (curl : Bool) :
    scalarAt (rowDemandView s K (decide ((R.long K).IsLowLabel ι)) curl) w =
      if curl then curlRowDemand A K ι else velocityRowDemand A K ι := by
  classical
  by_cases hl : (R.long K).IsLowLabel ι <;> cases curl <;>
    simp [rowDemandView, sourceCostView, rowErrorView, hl, h.cell, h.long, h.errors,
      Arithmetic.scalar, curlRowDemand, velocityRowDemand, longSourceCost]

theorem periodDemandView_eval :
    scalarAt (periodDemandView s K ι (labelTime ι)) w =
      (A.blocks K).freqCost ι * (2 * Real.pi * (labelTime ι : ℝ) * (D.modelErrors K).periodInverse) ^ 2 := by
  have mode : scalarAt (s.mode K ι 10) w = (A.blocks K).freqCost ι := h.mode K ι 3
  simp [periodDemandView, h.errors, h.pi, Arithmetic.scalar, mode]

open Classical in
theorem leakDemandView_eval (curl : Bool) :
    let g := Finset.univ.filter fun j => ι ∈ (Q.potential K).rowPartners j
    scalarAt (leakDemandView s K (g.toList.map Fin.val)
      (decide (∃ ι₀ ∈ D.mesh.tested K, ι₀ - ι ∈ (Q.potential K).harmonicLabels)) curl) w =
      if curl then curlLeakDemand A Q K ι else velocityLeakDemand A Q K ι := by
  classical
  dsimp only
  by_cases hh : ∃ ι₀ ∈ D.mesh.tested K, ι₀ - ι ∈ (Q.potential K).harmonicLabels
  all_goals cases curl <;>
    simp [leakDemandView, h.group, rowErrorView, hh, h.cell, h.long, h.errors,
      Arithmetic.scalar, curlLeakDemand, velocityLeakDemand, ← Finset.sum_filter]

open Classical in
theorem leakBudgetView_eval :
    scalarAt (leakBudgetView s K ι (decide ((R.long K).IsLowLabel ι))
      (decide (labelTime ι ≠ 0)) (decide (ι ∈ (A.blocks K).actuatorRows))
      (activeGroups (Q.potential K) ι).card) w =
      rowLeakBudget A Q K ι := by
  classical
  have wm := h.mode K ι 2
  have fm := h.mode K ι 3
  change scalarAt (s.mode K ι 9) w = (A.blocks K).leakWeight ι at wm
  change scalarAt (s.mode K ι 10) w = (A.blocks K).freqCost ι at fm
  by_cases hl : (R.long K).IsLowLabel ι
  all_goals
    by_cases ht : labelTime ι = 0
    all_goals by_cases ha : ι ∈ (A.blocks K).actuatorRows
    all_goals
      simp [leakBudgetView, rowCostView, longActivityView, Arithmetic.scalar, wm, fm, h.cell, h.long,
        rowLeakBudget, longRowTerm, longRowCost, hl, ht, ha, longActivityView_eval, Int.cast_natCast]
      by_cases hv : (R.long K).errVelocity = 0 ∧ (R.long K).errVorticity = 0 <;> simp [hv]

end
end AlpogeBuckmaster.Translation.AssemblyRows
