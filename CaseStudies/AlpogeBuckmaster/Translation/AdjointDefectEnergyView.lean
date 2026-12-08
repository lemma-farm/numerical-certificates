import Translation.AdjointDefectEnclosure

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode
noncomputable section

set_option maxHeartbeats 750000

/-- Keep the query unchanged while replacing the candidate by a view. -/
def energySampleView (p : TensorMap [P] [Q]) (k : ℕ) : TensorMap [P,Vec k,R0,Vec 3] [Q,Vec k,R0,Vec 3] :=
  let data : TensorMap [P,Vec k,R0,Vec 3] [P] := tensorMap [w,_q,_σ,_y] => yieldTensors [w]
  let query : TensorMap [P,Vec k,R0,Vec 3] [Vec k,R0,Vec 3] := tensorMap [_w,q,σ,y] => yieldTensors [q,σ,y]
  (data.pipeMaps p).pairMaps query

def EnergyLayout.onView (s : EnergyLayout Q m k) (p : TensorMap [P] [Q]) : EnergyLayout P m k where
  knots := p.pipeMaps s.knots
  heights := p.pipeMaps s.heights
  bound := p.pipeMaps s.bound
  sample := (energySampleView p k).pipeMaps s.sample

private theorem one (x : Tuple Tensor [Q]) : x = .cons (x.get .here) .nil := by
  cases x with | cons _ tail =>
  cases tail
  rfl

private theorem energySampleView_eval (p : TensorMap [P] [Q]) (w : Tensor P)
    (xs : Tuple Tensor [Vec k,R0,Vec 3]) :
    (energySampleView p k).eval (.cons w xs) = .cons (read p w) xs := by
  cases xs with | cons q xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs
  simp only [energySampleView, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((p.eval (.cons w .nil)).append (.cons q (.cons σ (.cons y .nil)))) = _
  rw [one (p.eval _)]
  rfl

private theorem read_view (p : TensorMap [P] [Q]) (g : TensorMap [Q] [A]) (w : Tensor P) :
    read (p.pipeMaps g) w = read g (read p w) := by
  unfold read
  rw [TensorMap.pipeMaps_eval, one (p.eval _)]
  rfl

theorem sampleVector_onView (s : EnergyLayout Q m k) (p : TensorMap [P] [Q]) (w : Tensor P)
    (q : Fin k → ℝ) (σ : ℝ) (y : Breakdown.Space) :
    sampleVector (s.onView p) w q σ y = sampleVector s (read p w) q σ y := by
  simp only [sampleVector, EnergyLayout.onView, TensorMap.pipeMaps_eval, sampleArgs, energySampleView_eval]

private theorem energyArgs_onView (s : EnergyLayout Q m k) (p : TensorMap [P] [Q]) (w : Tensor P)
    (xs : Tuple Tensor (Tests k)) :
    (energyArgs (s.onView p)).eval (.cons w xs) = (energyArgs s).eval (.cons (read p w) xs) := by
  cases xs with | cons ε xs =>
  cases xs with | cons q xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs
  simp only [energyArgs, EnergyLayout.onView, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  let t : Tuple Tensor [Vec k,R0,Vec 3] := .cons q (.cons σ (.cons y .nil))
  let D := p.eval (.cons w .nil)
  change (((((s.knots.eval D).append (s.heights.eval D)).append
    ((s.bound.eval D).append (s.bound.eval D))).append (.cons y .nil)).append
    ((s.sample.eval ((energySampleView p k).eval (.cons w t))).append (.cons ε .nil))) = _
  rw [energySampleView_eval, show D = .cons (read p w) .nil from one D]
  rfl

attribute [local irreducible] energyArgs

/-- A checked radial profile can be used on any parent tensor from which
its original candidate is projected. All height, cap and query slots are
pulled back together. -/
def EnergyChecks.onView {sset : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → ℝ → Breakdown.Space → ℝ}
    {B : ℝ} (p : TensorMap [P] [Q]) (w : Tensor P) (h : EnergyChecks (read p w) m sset f B) :
    EnergyChecks w m sset f B where
  layout := h.layout.onView p
  pass xs hp := by
    have pred : (energyCertificate h.layout).premise.Mem (read p w) xs := by
      cases xs with | cons ε xs =>
      exact hp
    have checked := h.pass xs pred
    unfold energyCertificate Region.Mem at checked ⊢
    simpa only [TensorMap.pipeMaps_eval, energyArgs_onView] using checked
  origin := by simpa only [EnergyLayout.onView, read_view] using h.origin
  ordered := by simpa only [EnergyLayout.onView, read_view] using h.ordered
  cap_eq := by simpa only [cap, EnergyLayout.onView, read_view] using h.cap_eq
  density_le q hq σ hσ y := by
    rw [sampleVector_onView]
    exact h.density_le q hq σ hσ y

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
