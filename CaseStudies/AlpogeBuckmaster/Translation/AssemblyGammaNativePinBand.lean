import Translation.AssemblyGammaNativePinChecks

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode
open Breakdown.CertCell
open CellCalculusRecord (FiniteLayout)
open PotentialEntry (PinCellLayout read)
open private packedPinColumn packedPinColumn_poly from Translation.AssemblyGammaNativePinChecks
noncomputable section

variable {s : RowShift.Layout n} {P Q : TensorTy}

private def validPinBand (l : FiniteLayout P s k) (S : Fin k → PinCellLayout Q n) (azimuth : ℕ) : Prop :=
  ∀ (K : Fin n) (i : Fin k) (ι : l.pairLabels), ι.val ∈ (s.mesh.cells K).band →
    ∀ L, ∀ ℓ ∈ (S i).labels L,
      let ξ := labelHarmonic azimuth ι.val
      let η := labelHarmonic azimuth ℓ
      (ξ ≠ η ∧ ξ ≠ -η) ∧
        ∀ u v : Fin 3, let η : Label := (labelTime ℓ, PinFourier.spin u + PinFourier.spin v)
          ξ ≠ η ∧ ξ ≠ -η

private instance (l : FiniteLayout P s k) (S : Fin k → PinCellLayout Q n) (azimuth : ℕ) :
    Decidable (validPinBand l S azimuth) := by
  unfold validPinBand
  infer_instance

/-- The band uses the same pin column as the bulk check. Harmonic separation
includes both reflected labels and the two tensor spins on the axis. -/
structure NativePinBandChecks (l : FiniteLayout P s k) (S : Fin k → PinCellLayout Q n)
    (azimuth : ℕ) (w : Tensor P) : Prop where
  columns : ∀ (K : Fin n) (i : Fin k) (ι : l.pairLabels), ι.val ∈ (s.mesh.cells K).band →
    ∀ a b, TreeGauge.EntriesVanish (PotentialEntry.read (packedPinColumn l K ι i a b) w)
  labels : 0 < PotentialEntry.read (pinBandFlag P (decide (validPinBand l S azimuth))) w
    (fun o => o.elim0)

private theorem NativePinBandChecks.valid (l : FiniteLayout P s k) (S : Fin k → PinCellLayout Q n)
    (azimuth : ℕ) (w : Tensor P) (h : NativePinBandChecks l S azimuth w) :
    validPinBand l S azimuth := by
  by_contra bad
  have flag := h.labels
  rw [show decide (validPinBand l S azimuth) = false from decide_eq_false_iff_not.mpr bad] at flag
  change (0 : ℝ) < ((0 : ℤ) : ℝ) at flag
  norm_num at flag

private theorem carriedLabels {p q k : ℕ} (e : p = q)
    (F : Fin k → CellMatField q) (G : Fin k → CellMatField p) (h : HEq F G) (i : Fin k) (K : Fin q) :
    (F i).labels K = (G i).labels (K.cast e.symm) := by
  subst q
  cases eq_of_heq h
  rfl

private theorem carriedBand {M N : CellMesh} (h : M = N) (K : Fin N.count) :
    N.band K = M.band (K.cast (congrArg CellMesh.count h).symm) := by
  subst M
  rfl

theorem pinBand_of_maps (l : FiniteLayout P s k) (S : Fin k → PinCellLayout Q n)
    (source : TensorMap [P] [Q]) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (azimuth : D.azimuthOrder = ProfileKey.azimuthOrder)
    (actual : HEq D.pinValues (fun i => PotentialEntry.decodePinCells (S i) (read source w)))
    (check : NativePinBandChecks l S ProfileKey.azimuthOrder w) :
    PairSurrogate.PinBandZeroChecks (l.profiles w D same) := by
  let cell (K : Fin D.mesh.count) : Fin n := K.cast (congrArg CellMesh.count same).symm
  have band (K : Fin D.mesh.count) : D.mesh.band K = (s.mesh.cells (cell K)).band :=
    carriedBand same K
  have labels (i : Fin k) (L : Fin D.mesh.count) : (D.pinValues i).labels L = (S i).labels (cell L) :=
    carriedLabels (congrArg CellMesh.count same) _ _ actual i L
  have freq (K : Fin D.mesh.count) (i : Fin k) (ι : l.pairLabels)
      (hb : ι.val ∈ D.mesh.band K) (L : Fin D.mesh.count) (ℓ : Label)
      (hℓ : ℓ ∈ (D.pinValues i).labels L) :=
    NativePinBandChecks.valid l S _ w check (cell K) i ι (band K ▸ hb) (cell L) ℓ (labels i L ▸ hℓ)
  constructor
  · intro K i ι hb hi a b
    have h := check.columns (cell K) i ⟨ι,hi⟩ (band K ▸ hb) a b
    rw [← packedPinColumn_poly l w D same K ⟨ι,hi⟩ i a b]
    change physical (fun u v => read (packedPinColumn l (cell K) ⟨ι,hi⟩ i a b) w
      (pairCoord u v)) = 0
    unfold physical
    simp only [h.at, MvPolynomial.C_0, zero_mul, Finset.sum_const_zero]
  · intro K i ι hb hi L ℓ hℓ
    dsimp only
    rw [azimuth]
    exact (freq K i ⟨ι,hi⟩ hb L ℓ hℓ).1
  · intro K i ι hb hi L ℓ hℓ u v
    dsimp only
    rw [azimuth]
    exact (freq K i ⟨ι,hi⟩ hb L ℓ hℓ).2 u v

end
end AlpogeBuckmaster.Translation.AssemblyGamma

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates AssemblyGamma
open private pinValues_actual from Translation.AssemblyGammaNativePinChecks
noncomputable section

/-- Static harmonic comparisons and raw zero-column tests for the native band. -/
def InputLayout.pinBandChecks (s : Reduction.Layout n width c e m) (a : Sources s P)
    (_v : InputLayout s a) (w : Tensor P) : Prop :=
  NativePinBandChecks (a.cells.forReduction s a.reduction)
    (LinkedPotentials.potentialLayout s.base.base).pinCells ProfileKey.azimuthOrder w

theorem InputLayout.pinBand_of_checks (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P) (azimuth : (v.inputs s a w).D.azimuthOrder = ProfileKey.azimuthOrder)
    (checks : v.pinBandChecks s a w) :
    PairSurrogate.PinBandZeroChecks ((a.cells.forReduction s a.reduction).profiles w (v.inputs s a w).D
      (cellMesh s a w v.reps (entries s a v.shells v.offset w))) :=
  pinBand_of_maps _ _ _ w _ _ azimuth (pinValues_actual s a v w) checks

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
