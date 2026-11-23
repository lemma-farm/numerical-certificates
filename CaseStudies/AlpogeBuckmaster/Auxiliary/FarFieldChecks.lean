import Certificate.FarField
import Auxiliary.FarFieldDomain
import Auxiliary.ShiftMesh
import Translation.WeightEnclosure

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellCert.GivenFields (IsChartParams)
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

abbrev vector (y : Space) : Tensor (Vec 3) := fun i => y (i 0)
abbrev complexVector (v : Fin 3 → ℂ) : Tensor (CVec 3) := fun i => v (i 0)

def tests (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    Tuple Tensor Tests :=
  .cons (scalar ε) (.cons (scalar p.1) (.cons (scalar p.2) (.cons (scalar σ)
    (.cons (scalar θ) (.cons (vector seed) (.cons (complexVector v) (.cons (vector u) .nil)))))))

def wallTable (s : Layout width n c e m) (w : Tensor (CVec width)) : Tensor (CellMesh.Data n) :=
  (s.walls.eval (.cons w .nil)).get .here

def shiftTable (s : Layout width n c e m) (w : Tensor (CVec width)) :
    Tensor (ShiftEnclosure.Data s.shift) :=
  (s.reference.eval (.cons w .nil)).get .here

def meshOf (s : Layout width n c e m) (w : Tensor (CVec width)) : Breakdown.CertCell.CellMesh :=
  CellMesh.decodeMesh s.mesh (wallTable s w)

theorem singleton_eq (a : Tuple Tensor [T]) : a = .cons (a.get .here) .nil := by
  cases a with | cons t tail =>
  cases tail
  rfl

private theorem domainArgs_eval (s : Layout width n c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (domainArgs s).eval (.cons w (tests ε p σ θ seed v u)) =
      .cons (wallTable s w) (planeTests ε p) := by
  simp only [domainArgs, pairMaps_eval, pipeMaps_eval]
  change (s.walls.eval (.cons w .nil)).append (planeTests ε p) = _
  rw [singleton_eq (s.walls.eval _)]
  rfl

theorem premise_mem (s : Layout width n c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (premise s).Mem w (tests ε p σ θ seed v u) ↔ 0 < ε ∧ p ∈ (meshOf s w).exterior ∩ halfPlane := by
  have h := exteriorDomain_mem s.mesh (wallTable s w) ε p
  unfold premise meshOf at *
  unfold Region.Mem at h ⊢
  rw [pipeMaps_eval, domainArgs_eval]
  exact h

theorem stepValue_eval (s : Layout width n c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (stepValue s).eval (.cons w (tests ε p σ θ seed v u)) =
      .cons (scalar (ShiftEnclosure.packedEntry (shiftTable s w) 0 (ShiftEnclosure.offStep s.shift))) .nil := by
  simp only [stepValue, pipeMaps_eval]
  change (readStep s.shift).eval (s.reference.eval (.cons w .nil)) = _
  rw [singleton_eq (s.reference.eval _)]
  apply congrArg (fun f : Tensor R0 => (Tuple.cons f .nil : Tuple Tensor [R0]))
  funext o
  exact ShiftEnclosure.readAt_eval _ _ _ _

theorem chart_valid_of_check (s : WeightEnclosure.Layout width c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : (WeightEnclosure.chartCheck s).Mem w (.cons (scalar ε) .nil)) :
    IsChartParams (WeightEnclosure.decodeWeights s w).chart := by
  unfold Region.Mem at p
  let entry (j : Fin width) := (CellRows.endpoint (.here : Slot [CVec width,R0] _) j).eval
    (.cons w (.cons (scalar ε) .nil))
  have read (j : Fin width) (o : Coord []) : entry j o = WeightEnclosure.readReal w j :=
    CellRows.endpoint_eval _ _ _ _
  have cap : WeightEnclosure.readReal w s.chartEps < 1/8 := by
    have q := p.2.2.2.1 scalarCoord
    change 0 < ∑ _ : Coord [], (1/8 - entry s.chartEps _) at q
    exact sub_pos.mp (by simpa [read, Coord] using q)
  have m : 0 < s.azimuthOrder := by
    have q := p.2.2.2.2.1 scalarCoord
    change 0 < ((s.azimuthOrder : ℤ) : ℝ) at q
    exact_mod_cast q
  exact ⟨(p.1 scalarCoord).trans_eq (read s.length scalarCoord),
    (p.2.1 scalarCoord).trans_eq (read s.coreRadius scalarCoord),
    (p.2.2.1 scalarCoord).trans_eq (read s.chartEps scalarCoord), cap, m⟩


attribute [local irreducible] TensorMap.eval Region.Mem signArgs referenceArgs meanArgs waveArgs

/-- Positive rows extracted from the same exterior premise and candidate. -/
structure Checks (s : Layout width n c e m) (w : Tensor (CVec width)) (ε : ℝ)
    (x : Tuple Tensor Tests) : Prop where
  chart : (WeightEnclosure.chartCheck s.weights).Mem w (.cons (scalar ε) .nil)
  step : 0 < ShiftEnclosure.packedEntry (shiftTable s w) 0 (ShiftEnclosure.offStep s.shift)
  signs : allPositive [[], [], [], []] (((signArgs s).pipeMaps signs).eval (.cons w x))
  strain : allPositive [[]] (((referenceArgs s).pipeMaps (FarFieldStrain.referenceSecants s.shift)).eval (.cons w x))
  mean : allPositive [[]] (((meanArgs s).pipeMaps FarFieldVort.mean).eval (.cons w x))
  wave : allPositive [[]] (((waveArgs s).pipeMaps FarFieldVort.wave).eval (.cons w x))

theorem checks_of_witness (s : Layout width n c e m) (w : (certificate s).witness)
    (ε : ℝ) (he : 0 < ε) (p : ℝ × ℝ) (hp : p ∈ (meshOf s w.val).exterior ∩ halfPlane)
    (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    Checks s w.val ε (tests ε p σ θ seed v u) := by
  let x := tests ε p σ θ seed v u
  have pre : (certificate s).premise.Mem w.val x :=
    (premise_mem s w.val ε p σ θ seed v u).2 ⟨he,hp⟩
  have h := w.property x pre
  simp only [certificate, Region.inter_mem] at h
  obtain ⟨chart, step, sign, strain, mean, wave⟩ := h
  have hc : (WeightEnclosure.chartCheck s.weights).Mem w.val (.cons (scalar ε) .nil) := by
    unfold chartRegion Region.Mem at chart
    rw [pipeMaps_eval, pairMaps_eval] at chart
    unfold Region.Mem
    have kept : (((keep width).eval (.cons w.val x)).append ((slackArg width).eval (.cons w.val x))) =
      .cons w.val (.cons (scalar ε) .nil) := by unfold TensorMap.eval keep slackArg; rfl
    rw [kept] at chart
    exact chart
  have hs : 0 < ShiftEnclosure.packedEntry (shiftTable s w.val) 0 (ShiftEnclosure.offStep s.shift) := by
    unfold Region.Mem at step
    change allPositive [[]] ((stepValue s).eval (.cons w.val (tests ε p σ θ seed v u))) at step
    rw [stepValue_eval] at step
    exact step.1 scalarCoord
  unfold Region.Mem at sign strain mean wave
  exact ⟨hc,hs,sign,strain,mean,wave⟩


end
end AlpogeBuckmaster.Translation.FarField
