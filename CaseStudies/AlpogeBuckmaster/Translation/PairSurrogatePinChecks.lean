import Translation.PairSurrogatePin

namespace AlpogeBuckmaster.Translation.PairSurrogate

open Breakdown.CertCell AssemblyGamma
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- Compare the expanded pin and profile columns on the union of their
finite monomial supports. -/
def PinBulkChecks (P : Profiles D degree) : Prop := by
  classical
  exact ∀ K i, ∀ ι ∈ P.labels, ∀ a b,
    let A := P.poly K ι (.inr i) (a,b)
    let B := bulkPinPoly D K i ι a b
    ∀ x ∈ A.support ∪ B.support, A.coeff x = B.coeff x

theorem PinBulkChecks.sound {P : Profiles D degree} (h : PinBulkChecks P) (K : Fin D.mesh.count)
    (i : Fin k) (ι : Label) (hi : ι ∈ P.labels) (a b : Fin 3) :
    P.poly K ι (.inr i) (a,b) = bulkPinPoly D K i ι a b := by
  classical
  apply MvPolynomial.ext
  intro x
  by_cases hx : x ∈ (P.poly K ι (.inr i) (a,b)).support ∪ (bulkPinPoly D K i ι a b).support
  · exact h K i ι hi a b x hx
  · rw [Finset.mem_union, not_or] at hx
    rw [MvPolynomial.notMem_support_iff.mp hx.1, MvPolynomial.notMem_support_iff.mp hx.2]

/-- Finite support test for a zero pin band. It checks the actual labels and
both second-order frame shifts on the axis. The non-band pin coefficients and
their shared boundary values are unrestricted. -/
structure PinBandZeroChecks (P : Profiles D degree) : Prop where
  polyZero : ∀ K i, ∀ ι ∈ D.mesh.band K, ι ∈ P.labels → ∀ a b,
    P.poly K ι (.inr i) (a,b) = 0
  offAxis : ∀ K i, ∀ ι ∈ D.mesh.band K, ι ∈ P.labels → ∀ L,
    ∀ ℓ ∈ (D.pinValues i).labels L, let ξ := labelHarmonic D.azimuthOrder ι
      let η := labelHarmonic D.azimuthOrder ℓ
      ξ ≠ η ∧ ξ ≠ -η
  axis : ∀ K i, ∀ ι ∈ D.mesh.band K, ι ∈ P.labels → ∀ L,
    ∀ ℓ ∈ (D.pinValues i).labels L, ∀ s t : Fin 3,
      let ξ := labelHarmonic D.azimuthOrder ι
      let η : Label := (labelTime ℓ, PinFourier.spin s + PinFourier.spin t)
      ξ ≠ η ∧ ξ ≠ -η

theorem PinBandZeroChecks.closedValue {P : Profiles D degree} (h : PinBandZeroChecks P)
    (K : Fin D.mesh.count) (i : Fin k) (ι : Label) (hb : ι ∈ D.mesh.band K)
    (hi : ι ∈ P.labels) (p : ℝ × ℝ) (a b : Fin 3) :
    P.decode K (.inr i) ι p a b =
      PinFourier.cellCoefficient (D.pinValues i) D.mesh.box D.azimuthOrder ι p a b := by
  classical
  rw [Profiles.decode, h.polyZero K i ι hb hi a b, map_zero]
  unfold PinFourier.cellCoefficient
  split
  · symm
    apply Finset.sum_eq_zero
    intro e he
    have mem := (Finset.mem_sigma.mp (Finset.mem_product.mp he).1).2
    have freq := h.axis K i ι hb hi e.1.1 _ mem e.2.2.2.1 e.2.2.2.2
    change labelHarmonic D.azimuthOrder ι ≠ PinFourier.axisHarmonic e ∧
      labelHarmonic D.azimuthOrder ι ≠ -PinFourier.axisHarmonic e at freq
    rw [PinFourier.halfProject, if_neg freq.1, if_neg freq.2, add_zero]
  · symm
    apply Finset.sum_eq_zero
    intro e he
    have mem := (Finset.mem_sigma.mp he).2
    have freq := h.offAxis K i ι hb hi e.1 e.2 mem
    simp [PinFourier.halfProject, freq.1, freq.2]

theorem PinBandZeroChecks.exactBand {P : Profiles D degree} (h : PinBandZeroChecks P)
    (closed : ClosedPinProfiles P R) (act : ActuatorProfilesMatch P R) : P.ExactBand R :=
  closed.exactBand act fun K i ι hb hi p _ a b => h.closedValue K i ι hb hi p a b

end
end AlpogeBuckmaster.Translation.PairSurrogate
