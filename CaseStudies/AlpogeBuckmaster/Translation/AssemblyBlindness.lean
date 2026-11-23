import Translation.AssemblyEliminationHead
import Translation.AssemblyEliminationFields
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyBlindness
open NumericalCertificates RealNode Breakdown.CertCell CellCalculus Assembly Matrix
open ComplexNode (CMat)
open TreeGauge (EntriesVanish productValue productValue_at)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}
variable {A : AssemblyEntry D R} {T : TreeEntry D R}

/-- The axes are the same finite cell coordinates used by the assembly and tree. -/
def rowMapTable (A : AssemblyEntry D R) (K : Fin D.mesh.count)
    (e : CellVars D R K ≃ Fin width) : Tensor (CMat (A.blocks K).rowCount width) :=
  fun o => (A.blocks K).rowMap (o 0) (e.symm (o 1))

def gaugeTable (T : TreeEntry D R) (K : Fin D.mesh.count)
    (e : CellVars D R K ≃ Fin width) : Tensor (CMat width T.gauge.count) :=
  fun o => T.gaugeDir K (o 1) (e.symm (o 0))

def headTable (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (e : CellVars D R K ≃ Fin width) (f : D.mesh.resolved K ≃ Fin labels) :
    Tensor (CMat width labels) :=
  fun o => AssemblyElimination.finiteHeadUnit (R := R) K (f.symm (o 1)).1 (e.symm (o 0))

private theorem rowMap_mulVec_zero {K : Fin D.mesh.count} (e : CellVars D R K ≃ Fin width)
    (directions : Tensor (CMat width n)) (check : EntriesVanish (productValue (rowMapTable A K e) directions))
    (j : Fin n) :
    (A.blocks K).rowMap *ᵥ (fun v => directions (pairCoord (e v) j)) = 0 := by
  funext i
  have h := check.at i j
  rw [productValue_at, ← e.sum_comp] at h
  simpa only [rowMapTable, Matrix.mulVec, dotProduct, Function.comp_apply, Pi.zero_apply,
    show ∀ (x : Fin (A.blocks K).rowCount) (y : Fin width), (pairCoord x y) 0 = x from fun _ _ => rfl,
    show ∀ (x : Fin (A.blocks K).rowCount) (y : Fin width), (pairCoord x y) 1 = y from fun _ _ => rfl,
    Equiv.symm_apply_apply] using h

theorem rows_gauge_blind_of_checks {K : Fin D.mesh.count} (e : CellVars D R K ≃ Fin width)
    (check : EntriesVanish (productValue (rowMapTable A K e) (gaugeTable T K e))) :
    ∀ c : Fin T.gauge.count, (A.blocks K).rowMap *ᵥ T.gaugeDir K c = 0 := by
  intro c
  have h := rowMap_mulVec_zero e _ check c
  have eval : (fun v => gaugeTable T K e (pairCoord (e v) c)) = T.gaugeDir K c := by
    funext v
    change T.gaugeDir K c (e.symm (e v)) = T.gaugeDir K c v
    rw [Equiv.symm_apply_apply]
  rwa [eval] at h

theorem rows_head_blind_of_checks {K : Fin D.mesh.count} (e : CellVars D R K ≃ Fin width)
    (f : D.mesh.resolved K ≃ Fin labels)
    (valid : IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K))
    (check : EntriesVanish (productValue (rowMapTable A K e) (headTable D R K e f))) :
    ∀ ι : D.mesh.resolved K, (A.blocks K).rowMap *ᵥ headUnit D R K ι.1 = 0 := by
  intro ι
  have h := rowMap_mulVec_zero e _ check (f ι)
  have eval : (fun v => headTable D R K e f (pairCoord (e v) (f ι))) = headUnit D R K ι.1 := by
    funext v
    change AssemblyElimination.finiteHeadUnit (R := R) K (f.symm (f ι)).1 (e.symm (e v)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, AssemblyElimination.finiteHeadUnit_eq K _ valid]
  rwa [eval] at h

variable (D R)

abbrev PressureDatum (K : Fin D.mesh.count) :=
  {d : CellVar D.mesh K (R.layouts K) // isPressureDatum ((R.layouts K).layout d.1.1) d.2 = true}

def pressureCoord {K : Fin D.mesh.count} (d : PressureDatum D R K) : CellVars D R K :=
  .inl (.inl d.1)

variable {D R}
variable {K : Fin D.mesh.count}

/-- Test each pressure row and corresponding column of the same matrix. -/
def PressureMatrixChecks (q : PressureDatum D R K ≃ Fin pressure)
    (e : CellVars D R K ≃ Fin width) (M : Matrix (CellVars D R K) (CellVars D R K) ℂ) : Prop :=
  EntriesVanish (fun o : Coord [pressure,width] => M (pressureCoord D R (q.symm (o 0))) (e.symm (o 1))) ∧
  EntriesVanish (fun o : Coord [pressure,width] => M (e.symm (o 1)) (pressureCoord D R (q.symm (o 0))))

theorem PressureMatrixChecks.at {q : PressureDatum D R K ≃ Fin pressure} {e : CellVars D R K ≃ Fin width}
    {M : Matrix (CellVars D R K) (CellVars D R K) ℂ} (h : PressureMatrixChecks q e M)
    (d : PressureDatum D R K) (j : CellVars D R K) :
    M (pressureCoord D R d) j = 0 ∧ M j (pressureCoord D R d) = 0 := by
  have left := h.1.at (q d) (e j)
  have right := h.2.at (q d) (e j)
  change M (pressureCoord D R (q.symm (q d))) (e.symm (e j)) = 0 at left
  change M (e.symm (e j)) (pressureCoord D R (q.symm (q d))) = 0 at right
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at left right
  exact ⟨left, right⟩

/-- Restrict the checked coefficient table to pressure columns and to the finite label support. -/
def PressureSourceChecks (q : PressureDatum D R K ≃ Fin pressure)
    (support : Finset (ℤ × ℤ)) (P : (ℤ × ℤ) → CellVars D R K → Fin 12 →
      AssemblyElimination.Coeff degree) : Prop :=
  ∀ (ι : support) j (u : Fin (degree + 1)),
    EntriesVanish (fun o : Coord [pressure,degree+1] => P ι.1 (pressureCoord D R (q.symm (o 0))) j u (o 1))

theorem PressureSourceChecks.coeff_zero {q : PressureDatum D R K ≃ Fin pressure} {support : Finset (ℤ × ℤ)}
    {P : (ℤ × ℤ) → CellVars D R K → Fin 12 → AssemblyElimination.Coeff degree}
    (h : PressureSourceChecks q support P) (ι : support) (d : PressureDatum D R K) (j : Fin 12) :
    P ι.1 (pressureCoord D R d) j = 0 := by
  funext u v
  have hzero := (h ι j u).at (q d) v
  change P ι.1 (pressureCoord D R (q.symm (q d))) j u v = 0 at hzero
  rwa [Equiv.symm_apply_apply] at hzero

theorem PressureSourceChecks.eval_zero {q : PressureDatum D R K ≃ Fin pressure} {support : Finset (ℤ × ℤ)}
    {P : (ℤ × ℤ) → CellVars D R K → Fin 12 → AssemblyElimination.Coeff degree}
    (h : PressureSourceChecks q support P) (ι : support) (d : PressureDatum D R K)
    (p : ℝ × ℝ) (j : Fin 12) :
    AssemblyElimination.eval (D.mesh.box K) (P ι.1 (pressureCoord D R d) j) p = 0 := by
  rw [h.coeff_zero ι d j]
  simp [AssemblyElimination.eval]

/-- The pressure checks are indexed by the decoded matrices and source coefficients. -/
structure PressureChecks (A : AssemblyEntry D R) (P : CouplingEntries D R) (K : Fin D.mesh.count)
    (q : PressureDatum D R K ≃ Fin pressure) (e : CellVars D R K ≃ Fin width)
    (support : Finset (ℤ × ℤ)) (B : AssemblyElimination.BandFields (CellVars D R K) (A.blocks K).rowCount degree) : Prop where
  potential : PressureMatrixChecks q e (A.blocks K).potentialKept
  pairing : PressureMatrixChecks q e (A.blocks K).pairingKept
  port : PressureMatrixChecks q e (P.potential K).portForm
  potentialSource : PressureSourceChecks q support B.potential
  pairingSource : PressureSourceChecks q support B.pairing
  bandMap : PressureSourceChecks q support B.map

theorem PressureChecks.pressure_blind {P : CouplingEntries D R}
    {q : PressureDatum D R K ≃ Fin pressure} {e : CellVars D R K ≃ Fin width}
    {support : Finset (ℤ × ℤ)}
    {B : AssemblyElimination.BandFields (CellVars D R K) (A.blocks K).rowCount degree}
    (h : PressureChecks A P K q e support B)
    (sources : B.Matches (B := A.blocks K) (D.mesh.box K) support)
    (outside : ∀ ι ∉ support, ∀ v p j, (A.blocks K).potentialSource ι v p j = 0 ∧
      (A.blocks K).pairingSource ι v p j = 0 ∧ (A.blocks K).bandMap ι v p j = 0)
    (top : ∀ (d : PressureDatum D R K) j, (A.blocks K).top (pressureCoord D R d) j = 0 ∧
      (A.blocks K).top j (pressureCoord D R d) = 0)
    (topBlock : ∀ (d : PressureDatum D R K) ι j, (A.blocks K).topBlock ι (pressureCoord D R d) j = 0 ∧
      (A.blocks K).topBlock ι j (pressureCoord D R d) = 0)
    (d : CellVar D.mesh K (R.layouts K)) (hd : isPressureDatum ((R.layouts K).layout d.1.1) d.2 = true) :
    (∀ j, (A.blocks K).potentialKept (Sum.inl (Sum.inl d)) j = 0 ∧
      (A.blocks K).potentialKept j (Sum.inl (Sum.inl d)) = 0 ∧
      (A.blocks K).pairingKept (Sum.inl (Sum.inl d)) j = 0 ∧
      (A.blocks K).pairingKept j (Sum.inl (Sum.inl d)) = 0 ∧
      (A.blocks K).top (Sum.inl (Sum.inl d)) j = 0 ∧ (A.blocks K).top j (Sum.inl (Sum.inl d)) = 0 ∧
      (P.potential K).portForm (Sum.inl (Sum.inl d)) j = 0 ∧
      (P.potential K).portForm j (Sum.inl (Sum.inl d)) = 0) ∧
    (∀ ι, (A.blocks K).topBlock ι (Sum.inl (Sum.inl d)) = 0 ∧
      ∀ j, (A.blocks K).topBlock ι j (Sum.inl (Sum.inl d)) = 0) ∧
    (∀ ι p j, (A.blocks K).potentialSource ι (Sum.inl (Sum.inl d)) p j = 0 ∧
      (A.blocks K).pairingSource ι (Sum.inl (Sum.inl d)) p j = 0 ∧
      (A.blocks K).bandMap ι (Sum.inl (Sum.inl d)) p j = 0) := by
  let dp : PressureDatum D R K := ⟨d, hd⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j
    obtain ⟨pl, pr⟩ := h.potential.at dp j
    obtain ⟨ql, qr⟩ := h.pairing.at dp j
    obtain ⟨tl, tr⟩ := top dp j
    obtain ⟨fl, fr⟩ := h.port.at dp j
    exact ⟨pl, pr, ql, qr, tl, tr, fl, fr⟩
  · intro ι
    exact ⟨funext fun j => (topBlock dp ι j).1, fun j => (topBlock dp ι j).2⟩
  · intro ι p j
    by_cases hi : ι ∈ support
    · exact ⟨(sources.potential ι hi _ j p).trans (h.potentialSource.eval_zero ⟨ι, hi⟩ dp p j),
        (sources.pairing ι hi _ j p).trans (h.pairingSource.eval_zero ⟨ι, hi⟩ dp p j),
        (sources.map ι hi _ j p).trans (h.bandMap.eval_zero ⟨ι, hi⟩ dp p j)⟩
    · exact outside ι hi _ p j

end
end AlpogeBuckmaster.Translation.AssemblyBlindness
