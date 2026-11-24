import Translation.AssemblyGammaNativeRange
import Translation.AssemblyEliminationRange

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates RealNode TreeCandidate.Program
open ComplexNode (CMat CVec)
open Breakdown.CertCell Assembly CellCalculus AssemblyElimination
open private isRow phase allowsImaginary from Translation.AssemblyEliminationRange
open private rangePhase from Translation.AssemblyGammaNativeRange

noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}

def paperRangeColumnEquiv {K : Fin D.mesh.count}
    (s : T.Slaved ≃ Fin slaves) (g : Fin T.gauge.count ≃ Fin gauges)
    (l : (D.mesh.resolved K : Type) ≃ Fin labels) (r : CellVars D R K ≃ Fin rows) :
    RangeColumn T K ≃ NativeRangeColumn rows slaves gauges labels :=
  Equiv.sumCongr s (Equiv.sumCongr (Equiv.prodCongr g (Equiv.refl _))
    (Equiv.sumCongr (Equiv.prodCongr l (Equiv.refl _)) (Equiv.prodCongr r (Equiv.refl _))))

/-- The fixed assembler realizes the paper's real-coordinate range, with the
same order on every branch of the column type. -/
theorem nativeRangeMap_paper (W : RowEntry D R T) (K : Fin D.mesh.count)
    (head : (ℤ × ℤ) → CellVars D R K → ℂ)
    (s : T.Slaved ≃ Fin slaves) (g : Fin T.gauge.count ≃ Fin gauges)
    (l : (D.mesh.resolved K : Type) ≃ Fin labels) (r : CellVars D R K ≃ Fin rows)
    (S : Values P (CMat rows slaves)) (G : Values P (CMat rows gauges)) (H : Values P (Vec rows))
    (active allowImag : Fin rows → Bool) (mode : Fin rows → Option (Fin labels))
    (w : Tensor P)
    (ha : ∀ v, active (r v) = true ↔ isRow W K v)
    (hi : ∀ v, allowImag (r v) = allowsImaginary v)
    (hs : ∀ d a, read S w (pairCoord (r (.inl (.inl d))) (s a)) = W.rowVec K d a)
    (hg : ∀ v j, read G w (pairCoord (r v) (g j)) = T.gaugeDir K j v)
    (hh : ∀ v ι, (if mode (r v) == some (l ι) then (read H w (vecCoord (r v)) : ℂ) else 0) =
      head ι.1 v) (v : CellVars D R K) (c : RangeColumn T K) :
    read (nativeRangeMap S G H active allowImag mode) w
      (pairCoord (r v) (rangeColumnEquiv (paperRangeColumnEquiv s g l r c))) =
      rowRangeMatrixWithHead W K head v c := by
  rw [nativeRangeMap_at]
  by_cases hv : isRow W K v
  · have hact : active (r v) = true := (ha v).mpr hv
    rcases v with (d | p) | p
    · rcases c with a | ⟨j,b⟩ | ⟨ι,b⟩ | ⟨u,b⟩
      · simpa [paperRangeColumnEquiv, rangeEntry, hact, rowRangeMatrixWithHead, hv] using hs d a
      · simp [paperRangeColumnEquiv, rangeEntry, hact, rowRangeMatrixWithHead, hv, hg, rangePhase, phase]
      · let i := r (.inl (.inl d))
        change (if active i && mode i == some (l ι) then
          rangePhase b * (read H w (vecCoord i) : ℂ) else 0) = _
        rw [rowRangeMatrixWithHead, if_pos hv]
        change (if active i && mode i == some (l ι) then
          rangePhase b * (read H w (vecCoord i) : ℂ) else 0) =
          phase b * head ι.1 (.inl (.inl d))
        rw [← hh (.inl (.inl d)) ι]
        change (if active i && mode i == some (l ι) then
          rangePhase b * (read H w (vecCoord i) : ℂ) else 0) =
          rangePhase b * (if mode i == some (l ι) then (read H w (vecCoord i) : ℂ) else 0)
        simp only [show active i = true from hact, Bool.true_and]
        split_ifs <;> simp
      · simp [paperRangeColumnEquiv, rangeEntry, hact, rowRangeMatrixWithHead, hv]
    · exact (show False from hv).elim
    · exact (show False from hv).elim
  · have hact : active (r v) = false := Bool.eq_false_iff.mpr (fun z => hv ((ha v).mp z))
    rcases c with a | ⟨j,b⟩ | ⟨ι,b⟩ | ⟨u,b⟩
    · simp [paperRangeColumnEquiv, rangeEntry, hact, rowRangeMatrixWithHead, hv]
    · simp [paperRangeColumnEquiv, rangeEntry, hact, rowRangeMatrixWithHead, hv]
    · simp [paperRangeColumnEquiv, rangeEntry, hact, rowRangeMatrixWithHead, hv]
    · have he : r v = r u ↔ u = v := r.injective.eq_iff.trans eq_comm
      simp [paperRangeColumnEquiv, rangeEntry, hact, rowRangeMatrixWithHead, hv, hi, rangePhase, phase,
        he]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
