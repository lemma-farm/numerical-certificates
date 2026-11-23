import Translation.CellCalculusRecordPins
import Translation.PinFourierRegular
import Translation.PairSurrogatePin
import Translation.CellCalculusRecordRows

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates Breakdown.CertCell CellCalculus
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

theorem FiniteLayout.decodeWithPins_conditions (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (pin : Instance.IsPinInstance (l.withCharges w D same))
    (order : D.azimuthOrder ≠ 0)
    (h : CellCalculusConditions (l.withCharges w D same) (l.decode w D same)) :
    CellCalculusConditions (l.withCharges w D same) (l.decodeWithPins w D same) := by
  let Q := l.withCharges w D same
  refine withPinProfiles_conditions Q (l.decode w D same) (PinFourier.pinProfile Q) ?_ h
  intro K i ι
  have reg (a b : Fin 3) := PinFourier.pinProfile_regular pin order K i ι a b
  choose cap bounds using fun a b => (reg a b).2
  obtain ⟨c,hc⟩ := (Set.finite_range fun ab : Fin 3 × Fin 3 => cap ab.1 ab.2).bddAbove
  exact ⟨fun a b => (reg a b).1, c,fun p hp a b => (bounds a b p hp).trans (hc ⟨(a,b),rfl⟩)⟩

/-- The pin branch is exact on the closed box, and the actuator branch shares
the packed coefficients used by the baseline record. -/
theorem FiniteLayout.decodeWithPins_matches (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) :
    let Q := l.withCharges w D same
    let A := l.profiles w Q same
    let R := l.decodeWithPins w D same
    PairSurrogate.ClosedPinProfiles A R ∧ PairSurrogate.ActuatorProfilesMatch A R := by
  intro Q A R
  let B := l.decode w D same
  let P := PinFourier.pinProfile Q
  have source := l.profile_matches w D same
  refine ⟨⟨?_,?_⟩,⟨source.labels,?_⟩⟩
  · intro K i ι p hp a b
    exact withPinProfiles_pin Q B P K i ι p hp a b
  · intro K i ι p hp a b
    have outside : (withPinProfiles Q B P).pairProfile K (.inr i) ι p a b = B.pairProfile K (.inr i) ι p a b := by
      simp [withPinProfiles, hp]
    change (withPinProfiles Q B P).pairProfile K (.inr i) ι p a b = A.decode K (.inr i) ι p a b
    rw [outside]
    exact congrFun (congrFun (congrFun (congrFun (congrFun (l.profile_eq w D same K) (.inr i)) ι) p) a) b
  · intro K ι hi i p a b
    exact (source.profiles K ι hi (.inl i) p a b).trans
      (withPinProfiles_actuator Q B P K i ι p a b).symm

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
