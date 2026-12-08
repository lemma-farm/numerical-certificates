import Translation.AssemblyRowFunctionalNativeStack
import Translation.AssemblyRowFunctionalNativeOwnScalar
import Translation.AdjointDefectScalars

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates RealNode TreeCandidate.Program
open ComplexNode (CMat CVec)
open AssemblyRows
open CellReductionCredit (ScalarMap scalarAt scalarCoord constant)
open private scalarAt_read from Translation.AdjointDefectScalars

noncomputable section

abbrev NativeRangeColumn (rows slaves gauges labels : ℕ) :=
  Fin slaves ⊕ (Fin gauges × Bool) ⊕ (Fin labels × Bool) ⊕ (Fin rows × Bool)

abbrev rangeWidth (rows slaves gauges labels : ℕ) := slaves + (gauges*2 + (labels*2 + rows*2))

def rangeColumnEquiv :
    NativeRangeColumn rows slaves gauges labels ≃ Fin (rangeWidth rows slaves gauges labels) :=
  let parts {n : ℕ} : (Fin n × Bool) ≃ Fin (n*2) :=
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr parts
    ((Equiv.sumCongr parts parts).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

private def rangePhase (imag : Bool) : ℂ := if imag then Complex.I else 1

private def phaseEntry (imag : Bool) : RowComplexMap P :=
  rowPairMap (constant (if imag then 0 else 1)) (constant (if imag then 1 else 0))

private theorem phaseEntry_at (imag : Bool) (w : Tensor P) :
    rowComplexAt (phaseEntry imag) w = rangePhase imag := by
  cases imag <;> apply Complex.ext <;> simp [phaseEntry, rangePhase]

private def headEntry (H : Values P (Vec rows)) (i : Fin rows) : ScalarMap P :=
  H.pipeMaps (AdjointDefectScalars.scalarAt i)

private theorem headEntry_at (H : Values P (Vec rows)) (i : Fin rows) (w : Tensor P) :
    scalarAt (headEntry H i) w = read H w (vecCoord i) := by
  change read (H.pipeMaps (AdjointDefectScalars.scalarAt i)) w scalarCoord = _
  rw [read_pipeMaps]
  exact scalarAt_read (read H w) i scalarCoord

private def entryMap (S : Values P (CMat rows slaves)) (G : Values P (CMat rows gauges))
    (H : Values P (Vec rows)) (active allowImag : Fin rows → Bool)
    (mode : Fin rows → Option (Fin labels)) (i : Fin rows) :
    NativeRangeColumn rows slaves gauges labels → RowComplexMap P
  | .inl a => if active i then rowCoefficientMap S i a else rowRealMap (constant 0)
  | .inr (.inl (j,b)) =>
    if active i then rowMulMap (phaseEntry b) (rowCoefficientMap G i j) else rowRealMap (constant 0)
  | .inr (.inr (.inl (j,b))) =>
    if active i && mode i == some j then rowMulMap (phaseEntry b) (rowRealMap (headEntry H i))
    else rowRealMap (constant 0)
  | .inr (.inr (.inr (j,b))) =>
    if !active i && i == j && (!b || allowImag i) then phaseEntry b else rowRealMap (constant 0)

/-- Assemble the real-coordinate range matrix. Each gauge, pressure, and
unused-row coordinate keeps its real and imaginary column in the fixed order. -/
def nativeRangeMap (S : Values P (CMat rows slaves)) (G : Values P (CMat rows gauges))
    (H : Values P (Vec rows)) (active allowImag : Fin rows → Bool)
    (mode : Fin rows → Option (Fin labels)) : Values P (CMat rows (rangeWidth rows slaves gauges labels)) :=
  RowMapProgram.stack fun i c =>
    let z := entryMap S G H active allowImag mode i (rangeColumnEquiv.symm c)
    (rowComponentMap false z, rowComponentMap true z)

def rangeEntry (S : Tensor (CMat rows slaves)) (G : Tensor (CMat rows gauges))
    (H : Tensor (Vec rows)) (active allowImag : Fin rows → Bool)
    (mode : Fin rows → Option (Fin labels)) (i : Fin rows) :
    NativeRangeColumn rows slaves gauges labels → ℂ
  | .inl a => if active i then S (pairCoord i a) else 0
  | .inr (.inl (j,b)) => if active i then rangePhase b * G (pairCoord i j) else 0
  | .inr (.inr (.inl (j,b))) =>
    if active i && mode i == some j then rangePhase b * (H (vecCoord i) : ℂ) else 0
  | .inr (.inr (.inr (j,b))) =>
    if !active i && i == j && (!b || allowImag i) then rangePhase b else 0

theorem nativeRangeMap_at (S : Values P (CMat rows slaves)) (G : Values P (CMat rows gauges))
    (H : Values P (Vec rows)) (active allowImag : Fin rows → Bool)
    (mode : Fin rows → Option (Fin labels)) (w : Tensor P) (i : Fin rows)
    (j : NativeRangeColumn rows slaves gauges labels) :
    read (nativeRangeMap S G H active allowImag mode) w (pairCoord i (rangeColumnEquiv j)) =
      rangeEntry (read S w) (read G w) (read H w) active allowImag mode i j := by
  rw [nativeRangeMap, RowMapProgram.stack_at]
  simp only [Equiv.symm_apply_apply, rowComponentMap_eval, Bool.false_eq_true, ite_false, ite_true]
  change rowComplexAt (entryMap S G H active allowImag mode i j) w = _
  rcases j with a | ⟨j,b⟩ | ⟨j,b⟩ | ⟨j,b⟩
  all_goals
    simp only [entryMap, rangeEntry]
    split_ifs <;> simp [phaseEntry_at, headEntry_at]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
