import Translation.ModeCoverLabels
import Auxiliary.ModeCover

namespace AlpogeBuckmaster.Translation.ModeCoverLabels

open Breakdown Breakdown.CertCell Breakdown.CertCell.TailBand
open NumericalCertificates ModeCover

noncomputable section

private abbrev Slack := {ε : ℝ // 0 < ε}

def frequencyQuery (D : CellLayerData k C nE nM)
    (frame : (Fin k → ℝ) → ℝ) (lower : ℝ) (a : D.cert.params × Slack) :=
  frequencyArgs (D.cert.period a.1) (frame a.1) lower a.2

def harmonicQuery (D : CellLayerData k C nE nM) (t : HarmonicTable n)
    (j : Fin 4) (bound : ℝ × ℝ → ℝ) {Z : Set (ℝ × ℝ)}
    (a : D.cert.params × Z × Slack) :=
  let h := D.bounds a.1
  harmonicArgs (t.amplitudes h (ampOf h j) (planePoint a.2.1)) (bound a.2.1) a.2.2

/-- One finite family of tensor programs for an exceptional label.
Parameters, physical points and positive slack are queries of those programs. -/
structure PieceReplays (w : Tensor W) (D : CellLayerData k C nE nM) (s : Layout nE nM)
    (ι : Label) (t : HarmonicTable n) (Z : Set (ℝ × ℝ)) (d : PieceData nE nM) where
  eps_freq : ∀ β, signedMember (s.eps β) (labelHarmonic s.azimuth ι) = true →
    Replay (shapes := [[]]) w (frequencyMargin (labelHarmonic s.azimuth ι))
      (frequencyQuery D (fun q => ((D.pieces q).epsP β).frame) (d.epsFreq β))
  mu_freq : ∀ β, signedMember (s.mu β) (labelHarmonic s.azimuth ι) = true →
    Replay (shapes := [[]]) w (frequencyMargin (labelHarmonic s.azimuth ι))
      (frequencyQuery D (fun q => ((D.pieces q).muP β).frame) (d.muFreq β))
  eps_inward : ∀ β j,
    Replay (shapes := [[]]) w (t.inwardMargin (s.eps β) (labelHarmonic s.azimuth ι))
      (harmonicQuery D t j (d.epsInward β j) (Z := Z))
  eps_outward : ∀ β j,
    Replay (shapes := [[]]) w (t.outwardMargin (s.eps β) (labelHarmonic s.azimuth ι))
      (harmonicQuery D t j (d.epsOutward β j) (Z := Z))
  mu_inward : ∀ β j,
    Replay (shapes := [[]]) w (t.inwardMargin (s.mu β) (labelHarmonic s.azimuth ι))
      (harmonicQuery D t j (d.muInward β j) (Z := Z))
  mu_outward : ∀ β j,
    Replay (shapes := [[]]) w (t.outwardMargin (s.mu β) (labelHarmonic s.azimuth ι))
      (harmonicQuery D t j (d.muOutward β j) (Z := Z))

theorem PieceReplays.sound {w : Tensor W} {D : CellLayerData k C nE nM}
    {s : Layout nE nM} {ι : Label} {t : HarmonicTable n} {Z : Set (ℝ × ℝ)}
    {d : PieceData nE nM} (checks : PieceReplays w D s ι t Z d) (q : D.cert.params)
    (hs : (D.bounds q).harmonics ⊆ t.support)
    (heps : ∀ β, ((D.pieces q).epsP β).modes = ↑(s.eps β))
    (hmu : ∀ β, ((D.pieces q).muP β).modes = ↑(s.mu β)) :
    PieceChecks s ι (D.pieces q) (D.cert.period q) (D.bounds q) Z d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β hb
    exact (frequencyMargin_iff _ _ _ _).1 fun ε hε => (checks.eps_freq β hb).positive (q,⟨ε,hε⟩)
  · intro β hb
    exact (frequencyMargin_iff _ _ _ _).1 fun ε hε => (checks.mu_freq β hb).positive (q,⟨ε,hε⟩)
  · intro p hp β j
    rw [heps]
    exact (t.inwardMargin_iff _ hs _ _ _ _ _).1 fun ε hε =>
      (checks.eps_inward β j).positive (q,⟨p,hp⟩,⟨ε,hε⟩)
  · intro p hp β j
    rw [heps]
    exact (t.outwardMargin_iff _ hs _ _ _ _ _).1 fun ε hε =>
      (checks.eps_outward β j).positive (q,⟨p,hp⟩,⟨ε,hε⟩)
  · intro p hp β j
    rw [hmu]
    exact (t.inwardMargin_iff _ hs _ _ _ _ _).1 fun ε hε =>
      (checks.mu_inward β j).positive (q,⟨p,hp⟩,⟨ε,hε⟩)
  · intro p hp β j
    rw [hmu]
    exact (t.outwardMargin_iff _ hs _ _ _ _ _).1 fun ε hε =>
      (checks.mu_outward β j).positive (q,⟨p,hp⟩,⟨ε,hε⟩)

end

end AlpogeBuckmaster.Translation.ModeCoverLabels
