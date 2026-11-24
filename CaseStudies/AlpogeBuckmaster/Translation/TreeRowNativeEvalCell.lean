import Translation.TreeCandidateNativeDatum

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates Breakdown.CertCell CellCalculus
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidate.Static (paperDatum paperDatum_at_native)
noncomputable section

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k}

set_option maxHeartbeats 500000 in
/-- The selected native slaved evaluation is its decoded paper source datum. -/
theorem evalCell_paper (p : TreeCandidate.Static.Plan l) (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues) (K : Fin D.mesh.count)
    (source : PaperVar l w D same K) (j : Fin p.slaved)
    (native : p.evalCell j = some ⟨nativeCell l w D same K,datumEquiv l w D same K source⟩) :
    (p.realize w D same keys).evalCell j = some ⟨K,source⟩ := by
  have decoder :
      (p.realize w D same keys).evalCell j =
        (p.evalCell j).map (fun a => paperDatum l w D same a.1 a.2) := by
    cases D with
    | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
        pinValues actuatorValues coercivity formCoercivity pinWeight =>
      change l.toLayout.mesh w = mesh at same
      subst mesh
      rfl
  exact decoder.trans ((congrArg (Option.map (fun a => paperDatum l w D same a.1 a.2)) native).trans
    (congrArg some (paperDatum_at_native l w D same K source)))

end
end AlpogeBuckmaster.Translation.TreeRowNative
