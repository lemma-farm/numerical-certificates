import Translation.TreeRowReasonNormalRanks
import Translation.TreeRowReasonPoly
import Auxiliary.TreeRowReasonNormalResidual

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellFormula Breakdown.CellCert.CellAnalysis
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable {K : Fin D.mesh.count} {d : CellVar D.mesh K (R.layouts K)}

/-- The scalar and row inputs are read from the one resolved layout and the shared row entry. -/
def normalTables (W : RowEntry D R T) (q : NormalChoice (R:=R) (K:=K) d)
    (e : T.Slaved ≃ Fin width) (pcoef : ℕ → ℝ) (pdeg : ℕ) : NormalResidualTables width (pdeg+1) where
  wanted o := W.rowVec K d (e.symm (o 0))
  degZero o := W.velRow K d.1 q.mode q.side 0 q.degree (e.symm (o 0))
  degOne o := W.velRow K d.1 q.mode q.side 1 q.degree (e.symm (o 0))
  right o := W.cornerRow K d.1 q.mode ((normalLayout R K d).segEnd q.side 1) q.velocityComponent (e.symm (o 0))
  left o := W.cornerRow K d.1 q.mode ((normalLayout R K d).segEnd q.side 0) q.velocityComponent (e.symm (o 0))
  vel o := W.velRow K d.1 q.mode q.side q.velocityComponent (o 0).val (e.symm (o 1))
  coef o := pcoef (o 0).val
  level := q.segment.level
  azi := azimuth (normalLayout R K d).order q.mode
  lo := q.segment.lo
  hi := q.segment.hi
  loTest := q.segment.test q.degree q.segment.lo
  hiTest := q.segment.test q.degree q.segment.hi

private theorem atVec (i : Fin n) : vecCoord i 0 = i := rfl
private theorem atFirst (i : Fin m) (j : Fin n) : pairCoord i j 0 = i := rfl
private theorem atSecond (i : Fin m) (j : Fin n) : pairCoord i j 1 = j := rfl

attribute [local irreducible] NormalPolyChecks NormalResidualChecks

/-- Finite test-coefficient, row residual, and native index checks imply the paper's normal reason. -/
theorem normalRow_of_checks (W : RowEntry D R T) (q : NormalChoice (R:=R) (K:=K) d)
    (e : T.Slaved ≃ Fin width) (pcoef : ℕ → ℝ) (pdeg : ℕ)
    (layout : IsHarmonicLayout D.azimuthOrder (D.mesh.box K) (R.layouts K).bases {d.1.1.1} (normalLayout R K d))
    (indices : NormalIndexChecks W q pdeg)
    (poly : NormalPolyChecks q.segment q.degree pdeg pcoef q.segment.radial)
    (row : NormalResidualChecks q.segment.radial (normalTables W q e pcoef pdeg)) :
    W.NormalRow K d pcoef pdeg := by
  obtain ⟨c,S,_,_,hLayout⟩ := layout
  have high : ∃ c₁, (normalLayout R K d).segEnd q.side 1 = some c₁ := by
    cases h : (normalLayout R K d).segEnd q.side 1 with
    | some c₁ => exact ⟨c₁,rfl⟩
    | none => have bad := (hLayout.segEnd_axis q.side 1 h).2.1; simp at bad
  obtain ⟨c₁,hc₁⟩ := high
  unfold RowEntry.NormalRow
  refine ⟨q.mode,q.side,q.degree,(normalLayout R K d).segEnd q.side 0,c₁,hc₁,
    hLayout.segEnd_spec q.side 1 c₁ hc₁, indices.cornerReady 1 c₁ hc₁, ?_, indices.velReady, ?_⟩
  · cases hc₀ : (normalLayout R K d).segEnd q.side 0 with
    | none =>
      have h := hLayout.segEnd_axis q.side 0 hc₀
      exact ⟨Bool.eq_false_of_not_eq_true h.1, h.2.2⟩
    | some c₀ =>
      exact ⟨rfl, hLayout.segEnd_spec q.side 0 c₀ hc₀, indices.cornerReady 0 c₀ hc₀⟩
  by_cases radial : q.segment.radial = true
  · left
    refine ⟨radial, ?_, ?_, ?_, ?_⟩
    · simpa only [NormalChoice.gradientComponent, radial, ite_true] using indices.datum
    · rcases hLayout.segment_on_side q.side with h | h
      · exact h.2.2.2.2
      · exact (h.1 radial).elim
    · intro u
      have test := normal_test_of_checks poly u
      simp only [radial, ite_true] at test
      simpa only [NormalChoice.segment, normalLayout] using test
    · funext a
      have identity := normalResidual_eq row (e a)
      simp only [NormalResidualTables.value, normalFormulaValue, normalTables, atVec, atFirst, atSecond,
        Equiv.symm_apply_apply, NormalChoice.velocityComponent, radial, ite_true, hc₁, RowEntry.cornerRow] at identity
      rw [Fin.sum_univ_eq_sum_range (fun i => (pcoef i : ℂ) * W.velRow K d.1 q.mode q.side 2 i a)] at identity
      simpa only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        neg_mul, NormalChoice.segment, normalLayout, RowEntry.cornerRow] using identity
  · right
    have horizontal : q.segment.radial = false := Bool.eq_false_of_not_eq_true radial
    refine ⟨horizontal, ?_, ?_, ?_⟩
    · simpa only [NormalChoice.gradientComponent, horizontal, Bool.false_eq_true, ite_false] using indices.datum
    · intro u
      have test := normal_test_of_checks poly u
      simp only [horizontal, Bool.false_eq_true, ite_false] at test
      simpa only [NormalChoice.segment, normalLayout] using test
    · funext a
      have identity := normalResidual_eq row (e a)
      simp only [NormalResidualTables.value, normalFormulaValue, normalTables, atVec, atFirst, atSecond,
        Equiv.symm_apply_apply, NormalChoice.velocityComponent, horizontal, Bool.false_eq_true, ite_false,
        hc₁, RowEntry.cornerRow] at identity
      rw [Fin.sum_univ_eq_sum_range (fun i => (pcoef i : ℂ) * W.velRow K d.1 q.mode q.side 0 i a)] at identity
      simpa only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        neg_mul, NormalChoice.segment, normalLayout, RowEntry.cornerRow] using identity

/-- The matching reason tag lets the same checks discharge the accounted-row condition. -/
theorem accounted_normal_of_checks (W : RowEntry D R T) (q : NormalChoice (R:=R) (K:=K) d)
    (e : T.Slaved ≃ Fin width) (pcoef : ℕ → ℝ) (pdeg : ℕ) (reason : W.reason K d = .normal pcoef pdeg)
    (layout : IsHarmonicLayout D.azimuthOrder (D.mesh.box K) (R.layouts K).bases {d.1.1.1} (normalLayout R K d))
    (indices : NormalIndexChecks W q pdeg)
    (poly : NormalPolyChecks q.segment q.degree pdeg pcoef q.segment.radial)
    (row : NormalResidualChecks q.segment.radial (normalTables W q e pcoef pdeg)) :
    W.Accounted K d := by
  simpa only [RowEntry.Accounted, reason] using normalRow_of_checks W q e pcoef pdeg layout indices poly row

/-- Certify the normal reason with DSL comparisons at every required source rank. -/
theorem accounted_normal_of_rankChecks (W : RowEntry D R T) (q : NormalChoice (R:=R) (K:=K) d)
    (e : T.Slaved ≃ Fin width) (pcoef : ℕ → ℝ) (pdeg : ℕ) (reason : W.reason K d = .normal pcoef pdeg)
    (layout : IsHarmonicLayout D.azimuthOrder (D.mesh.box K) (R.layouts K).bases {d.1.1.1} (normalLayout R K d))
    (datum : d.2 = CellDatum.sideGradient q.mode q.side q.gradientComponent q.degree)
    (bound : pdeg + 1 ≤ (normalLayout R K d).degSide + 2) (ranks : NormalRankChecks W q pdeg bound)
    (poly : NormalPolyChecks q.segment q.degree pdeg pcoef q.segment.radial)
    (row : NormalResidualChecks q.segment.radial (normalTables W q e pcoef pdeg)) :
    W.Accounted K d :=
  accounted_normal_of_checks W q e pcoef pdeg reason layout
    (NormalIndexChecks.of_rankChecks W q pdeg datum bound ranks) poly row

end
end AlpogeBuckmaster.Translation.TreeRowReason
