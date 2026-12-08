import Translation.InstanceDataModes
import Translation.InstanceDataSymmetries

namespace AlpogeBuckmaster.Translation.InstanceData
open Breakdown Breakdown.CertCell
noncomputable section

/-- Install the same weight tables, frames and speeds that the instance
predicate uses. The symmetry set contains the two required generators. -/
def install (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM) :
    CellLayerData k C nE nM :=
  withSymmetries {D with
    pieces := fun q => X.weights.pieces (X.epsFrame q) (X.muFrame q) X.epsSpeed X.muSpeed}

theorem isWeightInstance (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (values : Instance.IsWeightValues X.weights)
    (flip : Instance.IsFlipClosedValues X.weights X.epsMirror X.muMirror)
    (coercivity : X.weights.c = D.coercivity)
    (epsFrame : ∀ q β, X.epsFrame q (X.epsMirror β) = -X.epsFrame q β)
    (muFrame : ∀ q β, X.muFrame q (X.muMirror β) = -X.muFrame q β)
    (epsSpeed : ∀ β y, X.epsSpeed (X.epsMirror β) (flipPoint y) = X.epsSpeed β y)
    (muSpeed : ∀ β y, X.muSpeed (X.muMirror β) (flipPoint y) = X.muSpeed β y) :
    Instance.IsWeightInstance (install D X) X.weights X.epsFrame X.muFrame X.epsSpeed X.muSpeed
      X.epsMirror X.muMirror :=
  ⟨values, flip, fun _ _ => rfl, coercivity, epsFrame, muFrame, epsSpeed, muSpeed⟩

/-- Preserve the checked rows and pins while adding the decoded pieces and
symmetries. Both actuator exclusions refer to the installed pieces. -/
theorem isInstanceEntry (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (s : ModeLayout k nE nM) (modeValid : s.Valid)
    (azimuth : D.azimuthOrder = s.azimuth)
    (actuators : X.actuatorModes = s.actuators) (range : X.actuatorRange = s.actuatorRange)
    (eps : ∀ β, (X.weights.eps β).modes = ↑(s.eps β))
    (mu : ∀ β, (X.weights.mu β).modes = ↑(s.mu β))
    (rows : Instance.IsRowInstance D X.rowWeightMax)
    (pins : Instance.IsPinInstance D)
    (weights : Instance.IsWeightInstance (install D X) X.weights X.epsFrame X.muFrame X.epsSpeed
      X.muSpeed X.epsMirror X.muMirror) :
    Instance.IsInstanceEntry (install D X) X ∧
      Bridge.IsModeClass (install D X).cert.symmetries (install D X).azimuthOrder := by
  have hm := isActuatorInstance s modeValid (install D X) azimuth (fun _ _ => eps) (fun _ _ => mu)
  have hact : Instance.IsActuatorInstance (install D X) X.actuatorModes X.actuatorRange :=
    (actuators.symm ▸ range.symm ▸ hm)
  refine ⟨⟨?_,weights,hact,?_,generatedByClassSymmetries _⟩,
    isModeClass D.azimuthOrder (azimuth.symm ▸ modeValid.1)⟩
  · exact ⟨rows.values,rows.rowField_eq,rows.rowWeight_eq,rows.coercivity_pos,
      rows.rowBound_nonneg,rows.rowBound_ge⟩
  · exact ⟨pins.mesh_valid,pins.pin_eq,pins.closed⟩

end
end AlpogeBuckmaster.Translation.InstanceData
