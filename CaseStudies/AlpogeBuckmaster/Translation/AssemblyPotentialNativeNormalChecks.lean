import Translation.AssemblyPotentialNativeNormal
import Translation.AssemblyPotentialNativeMoments
import Translation.AssemblyPotentialNativeCharges

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Assembly CellCalculus Breakdown.CellCert.CellAnalysis
open AssemblyCellBlocks AssemblyGamma
open AssemblyRows (WeakMargins)
open private wallArgs column from Translation.AssemblyPotentialNativeNormal
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D}
variable {L : Axes D R} {Q : CouplingEntries D R}

private def slackPremise (P : TensorTy) : Region P [R0] :=
  ⟨[[]], .ret (.cons (.next .here) .nil)⟩

/-- The normal equation for a single matrix column and a single test
monomial is a fixed test on the common parent. -/
def MomentViews.normalCertificate (v : MomentViews P L Q) (walls : Fin D.mesh.count → TensorMap [P] Walls)
    (axis : Fin D.mesh.count → Bool) (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (j : Fin 12)
    (d : CellVars D R K) (ab : Fin (tailDegree (R := R) K ι j+1) × Fin (tailDegree (R := R) K ι j+1)) :
    Certificate P [R0] where
  premise := slackPremise P
  conclusion := normalRegion (v.port K ι j) (v.projection K ι j) (walls K) (L.var K d) ab.1 ab.2 (axis K)

/-- Recover the finite normal equation used by the exact port residual
without a semantic normal-projection assumption. -/
theorem MomentViews.normal_of_pass (v : MomentViews P L Q) (walls : Fin D.mesh.count → TensorMap [P] Walls)
    (axis : Fin D.mesh.count → Bool) (w : Tensor P) (mesh : IsCellMesh D.mesh)
    (walls_eq : ∀ K, (walls K).eval (.cons w .nil) = wallArgs (D.mesh.box K))
    (axis_eq : ∀ K, axis K = decide ((D.mesh.box K).r₁ = 0))
    (pass : ∀ K ι j d ab, let check := v.normalCertificate walls axis K ι j d ab
      IncludedAt w check.premise check.conclusion) :
    ∀ K ι j d, WeakMargins
      (fun ab : Fin (tailDegree (R := R) K ι j + 1) × Fin (tailDegree (R := R) K ι j + 1) =>
        -‖finitePair (D.mesh.box K) (lineWeight (D.mesh.box K))
          ((v.portPolys w).residual K ι j d) (monomial ab.1.val ab.2.val)‖ ^ 2) := by
  intro K ι j d
  apply weakMargins_of_nonneg
  intro ab
  let B := D.mesh.box K
  let F := finitePair B (lineWeight B) ((v.portPolys w).residual K ι j d) (monomial ab.1.val ab.2.val)
  change 0 ≤ -‖F‖^2
  by_cases h : F = 0
  · simp [h]
  · let ε := ‖F‖^2
    have pos : 0 < ε := pow_pos (norm_pos_iff.mpr h) _
    let xs : Tuple Tensor [R0] := .cons (fun _ => ε) .nil
    have pre : (v.normalCertificate walls axis K ι j d ab).premise.Mem w xs :=
      ⟨fun _ => pos,trivial⟩
    have result := pass K ι j d ab xs pre
    have eval := normalRegion_eval (v.port K ι j) (v.projection K ι j) (walls K) w B
      (mesh.box_valid K) (walls_eq K) (L.var K d) ab.1 ab.2 (axis K) (axis_eq K) ε
    change allPositive [[]] ((normalRegion (v.port K ι j) (v.projection K ι j) (walls K)
      (L.var K d) ab.1 ab.2 (axis K)).residuals.eval (.cons w (.cons (fun _ => ε) .nil))) at result
    rw [eval] at result
    have checked := result.1 (fun i => Fin.elim0 i)
    change 0 < ε - ‖F‖^2 at checked
    exact (lt_irrefl _ (by simpa only [ε,sub_self] using checked)).elim

end
end AlpogeBuckmaster.Translation.AssemblyPotential
