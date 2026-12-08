import Certificate.CellReductionCoverLabels
import Translation.ModeCoverWeightLabels
import Translation.WeightEnclosureReduction

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem InstanceData
noncomputable section

/-- Recover the label links on the same enclosed data used for finite cover
sampling. The bound dictionary is identified with the checked harmonic catalog. -/
theorem withWeightBounds_labelLinks (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label)
    (w : (certificate s p reps).witness) (D : CellLayerData (Parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (Parameters s))
    (cover : ModeCoverLabels.Layout e m) (x : Tensor P) (ts : Tuple Tensor T)
    (pass : (labelCheck s reps cover).Mem x ts) :
    let d := Reduction.decodedData s w.val reps D count B
    let X := Reduction.paperInstance s w.val
    let raw := Reduction.weightData s w.val
    let V := withWeightBounds s.weights.weights s.weights.bounds raw d X.epsFrame X.muFrame
    ModeCover.LabelLinks V cover (LabelAlignment.classes s.weights.weights cover) := by
  intro d X raw V
  have valid := LabelAlignment.valid_of_mem _ _ _ _ x ts pass
  have azi : d.azimuthOrder = ProfileKey.azimuthOrder := rfl
  rw [← harmonicCatalog_checked s p w, ← azi] at valid
  exact LabelAlignment.withWeightBounds_links _ _ _ _ _ _ _ valid

theorem labelLinks_of_reduction (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label)
    (w : (certificate s p reps).witness) (D : CellLayerData (Parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (Parameters s))
    (cover : ModeCoverLabels.Layout e m) (x : Tensor P) (ts : Tuple Tensor T)
    (pass : (labelCheck s reps cover).Mem x ts) :
    ModeCover.LabelLinks (Reduction.decodedData s w.val reps D count B) cover
      (LabelAlignment.classes s.weights.weights cover) := by
  have links := withWeightBounds_labelLinks s p reps w D count B cover x ts pass
  dsimp only at links
  rw [weightBoundsRetained s p reps w D count B] at links
  exact links

end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
