import Translation.InstanceDataModel

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates Breakdown Breakdown.CertCell
noncomputable section

/-- The actuator approximation uses the vector coefficients of an
InstanceModel table, projected from the same candidate for each actuator. -/
structure ActuatorModelLayout (P : TensorTy) (n k : ℕ) where
  layouts : Fin k → InstanceModel.Layout n
  coefficients : (l : Fin k) → TensorMap [P] [InstanceModel.Data (layouts l)]

def ActuatorModelLayout.data (s : ActuatorModelLayout P n k) (w : Tensor P) (l : Fin k) :
    Tensor (InstanceModel.Data (s.layouts l)) :=
  ((s.coefficients l).eval (.cons w .nil)).get .here

def ActuatorModelLayout.decode (s : ActuatorModelLayout P n k) (w : Tensor P) (l : Fin k) :
    CellVecField n :=
  (InstanceModel.model (s.layouts l) (s.data w l)).velocity

/-- Install exactly the tables read by the finite actuator row. -/
def ActuatorModelLayout.withActuatorValues (s : ActuatorModelLayout P n k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (count : D.mesh.count = n) : CellLayerData k C nE nM :=
  { D with actuatorValues := fun l => cast (congrArg CellVecField count.symm) (s.decode w l) }

theorem ActuatorModelLayout.closed (s : ActuatorModelLayout P n k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (count : D.mesh.count = n) (l : Fin k) :
    ((s.withActuatorValues w D count).actuatorValues l).IsConjugateClosed D.mesh.box := by
  subst n
  exact (InstanceModel.model_facts (s.layouts l) (s.data w l) D rfl).conjugate_closed.1

/-- The polynomial model is the real field assembled on the mesh from
the same coefficients used by the finite rows. -/
def cellActuatorModel (D : CellLayerData k C nE nM) (_K : Fin D.mesh.count)
    (l : ℕ) : ℝ → Space → Space :=
  if h : l < k then (D.actuatorValues ⟨l,h⟩).field D.mesh.box D.azimuthOrder else 0

@[simp] theorem cellActuatorModel_fin (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (l : Fin k) :
    cellActuatorModel D K l = (D.actuatorValues l).field D.mesh.box D.azimuthOrder := by
  simp only [cellActuatorModel, dite_eq_left l.isLt, Fin.eta]

theorem cellActuatorModel_outside (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (l : ℕ) (h : k ≤ l) : cellActuatorModel D K l = 0 := by
  exact dite_eq_right (not_lt.mpr h)


end
end AlpogeBuckmaster.Translation.AssemblyRows
