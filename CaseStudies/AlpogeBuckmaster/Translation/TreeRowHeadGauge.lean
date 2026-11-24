import Translation.AssemblyEliminationHead
import Translation.TreeRowNativeResidual

namespace AlpogeBuckmaster.Translation.TreeRowConditions
open NumericalCertificates Breakdown.CertCell CellCalculus Assembly Matrix RealNode
open Breakdown.CellCert.CellFormula (CellLayout)
open Breakdown.CellCert.CellCoordinates (SkeletonKey keyOf)
open TreeGauge (PressureFace productValue productValue_at adjointValue_at)
open AssemblyElimination (finitePresUnitMoment finitePresUnitMoment_eq finiteHeadUnit finiteHeadUnit_eq)
open private face from Translation.AssemblyEliminationHead
open private cellTable creditHead from Translation.TreeRowConditions
open private pair_eta from Translation.TreeCandidate
noncomputable section

private theorem dir_off_label (G : GaugeKey.GaugeKeyValues) (c : Fin G.count)
    (ι : ℤ × ℤ) (key : SkeletonKey) (h : ι ≠ G.classLabel c) :
    G.dir c ι key = 0 := by
  cases key <;> simp [GaugeKey.GaugeKeyValues.dir, GaugeKey.GaugeKeyValues.dirReal, h]

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}

private theorem gaugeSum (h : T.GaugeKeyConditions) (nonzero : D.azimuthOrder ≠ 0)
    (K : Fin D.mesh.count) (b : CellVar D.mesh K (R.layouts K))
    (valid : IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K)) :
    ∑ c, T.gaugeDir K c (.inl (.inl b)) = presUnitMoment ((R.layouts K).layout b.1.1) b.2 := by
  let ι := b.1
  let L := (R.layouts K).layout ι.1
  have layout : IsHarmonicLayout D.azimuthOrder (D.mesh.box K) (R.layouts K).bases {ι.1.1} L :=
    valid.layout_valid ι.1 ι.2
  obtain ⟨C, S, order, resolved, hL⟩ := layout
  have nz : (L.order : ℤ) ≠ 0 := by exact_mod_cast (hL.order_eq.trans order ▸ nonzero)
  rw [← finitePresUnitMoment_eq L hL.presSegment_valid]
  cases b with
  | mk lbl data =>
    rcases data with d | d | d | d | ⟨m,j,n⟩ | d | d | d
    all_goals try solve
      | simp [TreeEntry.gaugeDir, keyOf, finitePresUnitMoment, GaugeKey.GaugeKeyValues.dir,
          GaugeKey.GaugeKeyValues.dirReal]
    let F := face (L.presSegment j) n
    change (∑ c, (T.gauge.dirReal c lbl.1
      (.pressure (m : ℤ) F.radial F.level F.low F.high F.testCoef F.degree) : ℂ)) =
      if (m : ℤ) * L.order = 0 then ((F.top - F.bottom : ℝ) : ℂ) else 0
    by_cases mzero : (m : ℤ) = 0
    · rw [mzero, zero_mul, ite_eq_left rfl, ← F.unit_eq]
      have sum := h.unit_cover K ⟨lbl,.inr (.inr (.inr (.inr (.inl ⟨m,j,n⟩))))⟩
        ⟨F.radial,F.level,F.low,F.high,F.testCoef,F.degree,by
          change SkeletonKey.pressure (m : ℤ) F.radial F.level F.low F.high F.testCoef F.degree = _
          rw [mzero]⟩
      change (∑ c, T.gauge.dirReal c lbl.1
        (.pressure (m : ℤ) F.radial F.level F.low F.high F.testCoef F.degree)) =
        GaugeKey.unitMoment (.pressure (m : ℤ) F.radial F.level F.low F.high F.testCoef F.degree) at sum
      rw [mzero] at sum
      exact_mod_cast sum
    · rw [ite_eq_right (mul_ne_zero mzero nz)]
      simp [GaugeKey.GaugeKeyValues.dirReal, mzero]

set_option maxHeartbeats 600000 in
private theorem head_eq_sum (h : T.GaugeKeyConditions) (nonzero : D.azimuthOrder ≠ 0)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (valid : IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K)) :
    headUnit D R K ι = ∑ c ∈ Finset.univ.filter (fun c => T.gauge.classLabel c = ι), T.gaugeDir K c := by
  ext a
  rw [Finset.sum_apply]
  rcases a with (b | _) | _
  · by_cases eq : b.1.1 = ι
    · subst ι
      simp only [headUnit, eq_self, ite_true]
      rw [← gaugeSum h nonzero K b valid]
      apply (Finset.sum_subset (Finset.filter_subset _ _ ) ?_).symm
      intro c _ hc
      have ne : b.1.1 ≠ T.gauge.classLabel c := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, eq_comm] using hc
      exact dir_off_label _ _ _ _ ne
    · have zero : ∀ c ∈ Finset.univ.filter (fun c => T.gauge.classLabel c = ι),
          T.gaugeDir K c (.inl (.inl b)) = 0 := by
        intro c hc
        have label := (Finset.mem_filter.mp hc).2
        exact dir_off_label _ _ _ _ (label ▸ eq)
      simpa only [headUnit, ite_eq_right eq] using (Finset.sum_eq_zero zero).symm
  · simp [headUnit, TreeEntry.gaugeDir]
  · simp [headUnit, TreeEntry.gaugeDir]

/-- Pressure-unit cover writes each pressure head as the sum of gauge
directions of its label. The already checked gauge kernel suffices. -/
theorem headKernel_of_gauge (h : T.GaugeKeyConditions) (nonzero : D.azimuthOrder ≠ 0)
    (valid : ∀ K, IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K))
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    R.cellForm K *ᵥ headUnit D R K ι = 0 ∧ (R.cellForm K)ᴴ *ᵥ headUnit D R K ι = 0 := by
  rw [head_eq_sum h nonzero K ι (valid K), Matrix.mulVec_sum, Matrix.mulVec_sum]
  exact ⟨Finset.sum_eq_zero (fun c _ => (h.kernel K c).1),
    Finset.sum_eq_zero (fun c _ => (h.kernel K c).2)⟩

theorem headCredit_of_gauge (h : T.GaugeKeyConditions) (nonzero : D.azimuthOrder ≠ 0)
    (valid : ∀ K, IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K))
    (j : Fin R.creditCount) (e : Fin (R.creditPatch j).dataCount) (ι : ℤ × ℤ) :
    headUnit D R (R.creditOwner j e) ι (.inl (.inl (R.creditCoord j e))) = 0 := by
  rw [head_eq_sum h nonzero _ ι (valid _), Finset.sum_apply]
  exact Finset.sum_eq_zero fun c _ => h.credit j e c

set_option maxHeartbeats 700000 in
theorem headChecks_of_gauge {s : TreeCandidate.Layout R} (h : T.GaugeKeyConditions)
    (nonzero : D.azimuthOrder ≠ 0)
    (valid : ∀ K, IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K)) :
    HeadChecks s := by
  have credit (j : Fin R.creditCount) : creditHead (R := R) j = fun _ => 0 := by
    funext o
    change finiteHeadUnit (R := R) (R.creditOwner j (o 0)) (R.creditCoord j (o 0)).1.1
      (.inl (.inl (R.creditCoord j (o 0)))) = 0
    rw [finiteHeadUnit_eq _ _ (valid _)]
    exact headCredit_of_gauge h nonzero valid j (o 0) _
  refine ⟨?_, ?_, fun j => by rw [credit]; exact TreeRowNative.entriesVanish_zero _ _⟩
  all_goals
    intro K
    let row := s.cellRow K
    let mode := Fintype.equivFin (D.mesh.resolved K)
    let B := AssemblyBlindness.headTable D R K row mode
    have B_at (b : CellVars D R K) (j : Fin (Fintype.card (D.mesh.resolved K))) :
        B (pairCoord (row b) j) = headUnit D R K (mode.symm j).1 b := by
      calc
        _ = headUnit D R K (mode.symm j).1 (row.symm (row b)) :=
          congrFun (finiteHeadUnit_eq K _ (valid K)) _
        _ = _ := congrArg _ (row.symm_apply_apply b)
  · have eq : productValue (cellTable s K) B = fun _ => 0 := by
      funext o
      change Coord [s.rows K,Fintype.card (D.mesh.resolved K)] at o
      rw [← pair_eta o]
      calc
        productValue (cellTable s K) B (pairCoord (o 0) (o 1)) =
            ∑ i, cellTable s K (pairCoord (o 0) i) * B (pairCoord i (o 1)) :=
          productValue_at (cellTable s K) B (o 0) (o 1)
        _ = 0 := by
          rw [← row.sum_comp]
          calc
            _ = ∑ b, R.cellForm K (row.symm (o 0)) b * headUnit D R K (mode.symm (o 1)).1 b := by
              apply Finset.sum_congr rfl
              intro b _
              refine congrArg₂ (· * ·) ?_ (B_at b (o 1))
              change R.cellForm K (row.symm (o 0)) (row.symm (row b)) = _
              rw [Equiv.symm_apply_apply]
            _ = 0 := congrFun (headKernel_of_gauge h nonzero valid K (mode.symm (o 1)).1).1 _
    change TreeGauge.EntriesVanish (productValue (cellTable s K) B)
    rw [eq]
    exact TreeRowNative.entriesVanish_zero _ _
  · have eq : productValue (TreeGauge.adjointValue (cellTable s K)) B = fun _ => 0 := by
      funext o
      change Coord [s.rows K,Fintype.card (D.mesh.resolved K)] at o
      rw [← pair_eta o]
      calc
        productValue (TreeGauge.adjointValue (cellTable s K)) B (pairCoord (o 0) (o 1)) =
            ∑ i, TreeGauge.adjointValue (cellTable s K) (pairCoord (o 0) i) * B (pairCoord i (o 1)) :=
          productValue_at (TreeGauge.adjointValue (cellTable s K)) B (o 0) (o 1)
        _ = 0 := by
          rw [← row.sum_comp]
          calc
            _ = ∑ b, star (R.cellForm K b (row.symm (o 0))) * headUnit D R K (mode.symm (o 1)).1 b := by
              apply Finset.sum_congr rfl
              intro b _
              refine congrArg₂ (· * ·) ((adjointValue_at (cellTable s K) (o 0) (row b)).trans ?_)
                (B_at b (o 1))
              change star (R.cellForm K (row.symm (row b)) (row.symm (o 0))) = _
              rw [Equiv.symm_apply_apply]
            _ = 0 := congrFun (headKernel_of_gauge h nonzero valid K (mode.symm (o 1)).1).2 _
    change TreeGauge.EntriesVanish (productValue (TreeGauge.adjointValue (cellTable s K)) B)
    rw [eq]
    exact TreeRowNative.entriesVanish_zero _ _

end
end AlpogeBuckmaster.Translation.TreeRowConditions
