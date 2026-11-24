import Translation.AssemblyGammaNativeRangeLink

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates Breakdown.CertCell CellCalculus
open CellCalculusRecord (FiniteLayout)
open private paperNativeIndex from Translation.AssemblyGammaNativeRangeLink
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}
variable (cell : Tensor Q) (D : CellLayerData k C e m) (same : l.toLayout.mesh cell = D.mesh)

private theorem sumCasts_eq {A A' B B' C : Type} (a : A = A') (b : B = B') :
    Equiv.sumCongr (Equiv.sumCongr (Equiv.cast a) (Equiv.cast b)) (Equiv.refl C) =
      Equiv.cast (congrArg₂ (fun X Y => (X ⊕ Y) ⊕ C) a b) := by
  subst A'
  subst B'
  apply Equiv.ext
  rintro ((a | b) | c) <;> rfl

private theorem fieldsPaperRow_cast {M : CellMesh} (f : CellCalculusRecord.Fields k M)
    (D : CellLayerData k C e m) (same : M = D.mesh) (K : Fin D.mesh.count) :
    ∃ h, f.paperRow D same K = Equiv.cast h := by
  subst M
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 1000000 in
theorem nativePaperRow_eq (K : Fin D.mesh.count) :
    nativePaperRow cell D same K = l.paperRow cell D same K := by
  obtain ⟨h, eq⟩ := fieldsPaperRow_cast (l.fields cell D same) (l.withCharges cell D same) same K
  unfold nativePaperRow paperNativeIndex TreeRowNative.datumEquiv FiniteLayout.paperRow
  erw [sumCasts_eq, eq]
  let i := TreeRowNative.nativeCell l cell D same K
  have merge := Equiv.cast_trans h (l.toLayout.cellIndex_eq cell i)
  exact congrArg (fun coord => coord.trans (l.cellRow i)) merge

theorem nativePaperLabel_val (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    (nativePaperLabel cell D same K ι).val = (Fintype.equivFin (D.mesh.resolved K) ι).val := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh cell = mesh at same
    subst mesh
    rfl

end
end AlpogeBuckmaster.Translation.AssemblyGamma
