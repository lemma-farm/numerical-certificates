import Translation.CellCalculusRecordCredit

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open CellCalculusRecord (PatchLayout)
noncomputable section

/-- A decoded patch keeps its original table dimensions and incidences. -/
private def rebase {P : Bridge.CreditPatch} (a : CreditPatch.PlanarTables P dr dz)
    (c : Tensor (CMat P.dataCount P.dataCount)) :
    CreditPatch.PlanarTables (a.decode c) dr dz :=
  ⟨a.knots,a.height,a.charge,a.tests,a.side,a.form,a.inverse,a.trace⟩

private theorem rebase_decode {P : Bridge.CreditPatch} (a : CreditPatch.PlanarTables P dr dz)
    (c : Tensor (CMat P.dataCount P.dataCount)) :
    (rebase a c).decode c = a.decode c := by
  cases P
  rfl

private theorem rebase_checks {P : Bridge.CreditPatch} (a : CreditPatch.PlanarTables P dr dz)
    (c : Tensor (CMat P.dataCount P.dataCount)) (pass : CreditPatch.PlanarChecks a c) :
    CreditPatch.PlanarChecks (rebase a c) c := by
  cases P
  exact ⟨pass.geometry,pass.form,pass.energy,pass.dominance,pass.trace⟩

/-- Retarget the tests to the exact patch from the tree without changing any
of the tables. -/
theorem patch_at {P : TensorTy} (l : PatchLayout P) (w : Tensor P) (Q : Bridge.CreditPatch)
    (same : Q = l.decode w) (leaf : Tensor (CMat Q.dataCount Q.dataCount))
    (matrix_eq : ∀ o, leaf o = Q.credit (o 0) (o 1))
    (pass : CreditPatch.PlanarChecks (l.tables w) (l.creditData w)) :
    ∃ dr dz, ∃ tables : CreditPatch.PlanarTables Q dr dz,
      tables.decode leaf = Q ∧ CreditPatch.PlanarChecks tables leaf := by
  subst Q
  have coeff : leaf = l.creditData w := by
    funext o
    have coord : o = pairCoord (o 0) (o 1) := by
      funext i
      fin_cases i <;> rfl
    exact (matrix_eq o).trans ((l.credit_eq w (o 0) (o 1)).trans (congrArg (l.creditData w) coord.symm))
  subst leaf
  exact ⟨l.dr,l.dz,rebase (l.tables w) (l.creditData w),rebase_decode _ _,rebase_checks _ _ pass⟩

end
end AlpogeBuckmaster.Translation.CellReductionCredit
