import Translation.CoefficientEnclosure
import Translation.ModeCoverLabels
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open Breakdown Breakdown.CertCell
open Breakdown.PieceWeights Breakdown.CertCell.TailBand
open ModeCoverLabels
open private inward_weighted outward_weighted HarmonicTable.weighted_sum from Translation.ModeCoverLabels
noncomputable section

def tableSum (t : HarmonicTable n) (h : HarmonicBounds)
    (weight : Label → ℕ) (amp : Label → Space → ℝ) (y : Space) : ℝ :=
  ∑ j : Fin n, (t.weight weight j.val : ℝ) * t.amplitudes h amp y j

theorem tableSum_inward (t : HarmonicTable n) (h : HarmonicBounds)
    (hs : h.harmonics ⊆ t.support) (T : Finset Label) (ξ : Label) (amp : Label → Space → ℝ) (y : Space) :
    tableSum t h (inwardWeight T ξ) amp y = inward h ↑T amp ξ y := by
  rw [tableSum,HarmonicTable.weighted_sum t h hs,← inward_weighted]

theorem tableSum_outward (t : HarmonicTable n) (h : HarmonicBounds)
    (hs : h.harmonics ⊆ t.support) (T : Finset Label) (ξ : Label) (amp : Label → Space → ℝ) (y : Space) :
    tableSum t h (outwardWeight T ξ) amp y = outward h ↑T amp ξ y := by
  rw [tableSum,HarmonicTable.weighted_sum t h hs,← outward_weighted]

theorem tableSum_harmonics (t : HarmonicTable n) (h : HarmonicBounds)
    (hs : h.harmonics ⊆ t.support) (y : Space) :
    tableSum t h (fun _ => 1) h.ampGradW y = harmonicSum h y := by
  rw [tableSum,HarmonicTable.weighted_sum t h hs]
  simp [harmonicSum]

private theorem membership (T : Finset Label) (ξ : Label) :
    bit (signedMember T ξ) = ModeWeights.ind (inPiece (↑T : Set Label) ξ) := by
  simp [bit,signedMember,ModeWeights.ind,inPiece]

/-- Project the actual spatial values through the same finite buckets and
harmonic masks used by the mode-cover tests. -/
def finitePointData (s : Layout nE nM) (t : HarmonicTable n) (cls : s.Bucket → C)
    (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (wt : Space → ℝ)
    (ι : Label) (p : ℝ × ℝ) : PointData nE nM :=
  let y := planePoint p
  let ξ := labelHarmonic s.azimuth ι
  let e i := epsPoint (m.epsP i) y (bit (signedMember (s.eps i) ξ)) |frameFreq P (m.epsP i).frame ξ|
    (fun j => tableSum t h (inwardWeight (s.eps i) ξ) (ampOf h j) y)
    (fun j => tableSum t h (outwardWeight (s.eps i) ξ) (ampOf h j) y)
  let u i := muPoint (m.muP i) y (bit (signedMember (s.mu i) ξ)) |frameFreq P (m.muP i).frame ξ|
    (tableSum t h (inwardWeight (s.mu i) ξ) h.ampW y)
    (tableSum t h (inwardWeight (s.mu i) ξ) h.ampGradW y)
    (tableSum t h (outwardWeight (s.mu i) ξ) h.ampW y)
    (tableSum t h (outwardWeight (s.mu i) ξ) h.ampGradW y)
  { pointData m h wt (cls (s.classify ι)) y e u with
    harmonicSum := tableSum t h (fun _ => 1) h.ampGradW y }

theorem finitePointData_eq (s : Layout nE nM) (t : HarmonicTable n) (cls : s.Bucket → C)
    (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (wt : Space → ℝ)
    (ι : Label) (p : ℝ × ℝ)
    (hs : h.harmonics ⊆ t.support)
    (hcls : m.classOf (labelHarmonic s.azimuth ι) = cls (s.classify ι))
    (he : ∀ i, (m.epsP i).modes = ↑(s.eps i))
    (hm : ∀ i, (m.muP i).modes = ↑(s.mu i)) :
    finitePointData s t cls m P h wt ι p = exactPointData m P h wt s.azimuth ι p := by
  simp only [finitePointData,exactPointData,pointData,hcls,he,hm,membership,
    tableSum_inward _ _ hs,tableSum_outward _ _ hs,tableSum_harmonics _ _ hs]

theorem finiteModeCoefficients_eq (s : Layout nE nM) (t : HarmonicTable n) (cls : s.Bucket → C)
    (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (wt : Space → ℝ)
    (ι : Label) (p : ℝ × ℝ)
    (hs : h.harmonics ⊆ t.support)
    (hcls : m.classOf (labelHarmonic s.azimuth ι) = cls (s.classify ι))
    (he : ∀ i, (m.epsP i).modes = ↑(s.eps i))
    (hm : ∀ i, (m.muP i).modes = ↑(s.mu i)) :
    (finitePointData s t cls m P h wt ι p).coefficients =
      ModeCoefficients.ofPieces m P h wt s.azimuth ι p := by
  rw [finitePointData_eq s t cls m P h wt ι p hs hcls he hm]
  exact modeCoefficients_eq m P h wt s.azimuth ι p

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
