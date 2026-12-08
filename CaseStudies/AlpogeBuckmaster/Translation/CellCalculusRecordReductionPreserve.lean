import Translation.CellCalculusRecord
import Translation.CellCalculusRecordReduction

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstanceData.Reduction
noncomputable section

/-- The cell-calculus layer uses the earlier reduction's original row view. -/
def FiniteLayout.forReduction (s : InstanceData.Reduction.Layout n width c nE nM)
    (base : TensorMap [P] [InstanceData.Reduction.Data s])
    (l : FiniteLayout P (rowLayout s).rowShift (parameters s)) :
    FiniteLayout P (rowLayout s).rowShift (parameters s) :=
  { l with toLayout := { l.toLayout with rowView := base.pipeMaps (reductionRowView s) } }

theorem FiniteLayout.reductionRows (s : InstanceData.Reduction.Layout n width c nE nM)
    (base : TensorMap [P] [InstanceData.Reduction.Data s])
    (l : FiniteLayout P (rowLayout s).rowShift (parameters s)) (w : Tensor P) :
    (l.forReduction s base).toLayout.rowData w =
      PotentialEntry.read (reductionRowView s) (project base w) :=
  PotentialEntry.read_pipe base (reductionRowView s) w

theorem FiniteLayout.reductionMesh (s : InstanceData.Reduction.Layout n width c nE nM)
    (base : TensorMap [P] [InstanceData.Reduction.Data s])
    (l : FiniteLayout P (rowLayout s).rowShift (parameters s))
    (w : Tensor P) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    (l.forReduction s base).toLayout.mesh w = (decodedData s (project base w) reps D count B).mesh :=
  (congrArg (CellCalculusLayout.mesh (rowLayout s).rowShift) (l.reductionRows s base w)).trans
    (reduction_mesh_eq s (project base w) reps D count B)

private abbrev replaceCharges (D : CellLayerData k C nE nM)
    (ch : Option (Fin D.mesh.count) → ModeCharges) : CellLayerData k C nE nM :=
  { D with charges := ch }

private theorem row_of_charges (D : CellLayerData k C nE nM)
    (ch : Option (Fin D.mesh.count) → ModeCharges)
    (h : Instance.IsRowInstance D m) : Instance.IsRowInstance (replaceCharges D ch) m :=
  ⟨h.values,h.rowField_eq,h.rowWeight_eq,h.coercivity_pos,h.rowBound_nonneg,h.rowBound_ge⟩

private theorem partial_of_charges (D : CellLayerData k C nE nM)
    (ch : Option (Fin D.mesh.count) → ModeCharges)
    (h : ReductionCandidate.PartialChecks D X N B) :
    ReductionCandidate.PartialChecks (replaceCharges D ch) X N B := by
  let v := h.shape_valueSets
  let p := h.instantiation.1
  let r := h.instantiation.2.1
  let a := h.instantiation.2.2
  let j := h.shift_numbers
  let l := h.adjoint_links
  let c := h.cell_constants
  refine ⟨h.azimuth,?_,?_,h.coerciveL2_ge,h.coercivePin_ge,?_,?_,?_,?_,row_of_charges D ch h.row_instance⟩
  · obtain ⟨F,S,H,g,t⟩ := h.given_shape
    exact ⟨F,S,H,
      ⟨g.jets,g.model_eq,g.params_valid,g.actuatorParams_valid,g.actuators_valid,g.azimuth_eq,
        g.actuatorAzimuth_eq,g.given_eq,g.givenHess_eq,g.labels_cover,g.labels_symm,g.actuator_eq,
        g.actuatorModes_eq⟩,
      ⟨t.actuator_eq,t.actuatorParams_valid,t.actuators_valid,t.edge_break,t.radius_le,t.mesh_covers⟩⟩
  · exact ⟨v.period_pos,v.weight_pos,v.weight_const,v.harmonics_neg,v.harmonics_zero,
      v.harmonics_flip,v.labels_in⟩
  · exact ⟨⟨p.params_valid,p.step_valid,p.centre_valid,p.centreOrigin_valid,p.tangent_valid,
      p.tangentOrigin_valid,p.azimuth_eq,p.profile_eq,p.profileSecondDeriv_eq,p.target_eq⟩,
      ⟨r.centre_valid,r.tangent_valid,r.pressureGrad_eq⟩,
      ⟨a.params_valid,a.azimuth_eq,a.field_valid,a.highOrder_ge,a.adjoint_eq⟩⟩
  · exact ⟨j.centreSup_nonneg,j.centreGrad_nonneg,j.boxSup_nonneg,j.boxGrad_nonneg,j.centre_sup,j.box_sup,
      j.centre_grad,j.box_grad,j.gap_sum,j.shift_sum⟩
  · exact ⟨l.field_eq,l.coupling_eq,l.fitted_empty,l.centre_eq,l.free_eq,l.centrePeriod_eq,l.periodRate_eq⟩
  · exact ⟨c.weightFn_eq,c.coercivity_eq,c.pinWeight_eq,c.mesh_valid,c.azimuth_ge,c.rowWeightMax_eq⟩

private theorem reduction_of_charges (D : CellLayerData k C nE nM)
    (ch : Option (Fin D.mesh.count) → ModeCharges) (h : ReductionAdjoint.Checks D X N B) :
    ReductionAdjoint.Checks (replaceCharges D ch) X N B := by
  let pot := h.base.potential_entries
  exact ⟨⟨⟨partial_of_charges D ch h.base.toChecks.toPartialChecks,
      ⟨pot.params_valid,pot.series_valid,pot.pins_valid,pot.centre_eq,pot.pins_eq,pot.pinField_eq⟩⟩,
      h.base.frozen_form⟩,h.adjoint_quadratic,h.adjoint_l2,h.adjointL2_nonneg⟩

private theorem instance_of_charges (D : CellLayerData k C nE nM)
    (ch : Option (Fin D.mesh.count) → ModeCharges) (h : Instance.IsInstanceEntry D X) :
    Instance.IsInstanceEntry (replaceCharges D ch) X := by
  let w := h.weights
  let a := h.actuators
  let p := h.pins
  exact ⟨row_of_charges D ch h.rows,
    ⟨w.values,w.flip,w.pieces_eq,w.c_eq,w.eps_frame_flip,w.mu_frame_flip,w.eps_speed_flip,w.mu_speed_flip⟩,
    ⟨a.azimuth_pos,a.modes_bound,a.eps_avoid,a.mu_avoid⟩,⟨p.mesh_valid,p.pin_eq,p.closed⟩,h.symmetries⟩

/-- Install local cell charges on the same layer as the verified reduction,
instance and mode class. -/
theorem FiniteLayout.prior_of_charges (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (h : ReductionAdjoint.Checks D X N B) (instanceEntry : Instance.IsInstanceEntry D X)
    (mode : Bridge.IsModeClass D.cert.symmetries D.azimuthOrder) :
    let Q := l.withCharges w D same
    ReductionAdjoint.Checks Q X N B ∧ Instance.IsInstanceEntry Q X ∧
      Bridge.IsModeClass Q.cert.symmetries Q.azimuthOrder := by
  intro Q
  exact ⟨reduction_of_charges D Q.charges h,instance_of_charges D Q.charges instanceEntry,mode⟩

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
