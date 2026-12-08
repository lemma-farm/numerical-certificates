import Translation.InstanceDataReductionModel

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CertCell.CellCalculus (IsPeriodModel)
noncomputable section

set_option maxHeartbeats 800000 in
private theorem modelError_period (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (K : Fin n) :
    ((decodedData s w reps D count B).modelErrors K).periodInverse =
      (InstanceModel.errors s.model (polynomialData s w) K).periodInverse := by
  cases D
  dsimp only at count
  subst n
  rfl

private abbrev modelDecoded (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n) :=
  ModelCandidate.decodedData (modelLayout s) (ModelLink.modelData (modelLayout s) (modelView s w)) reps D count

private abbrev referenceCell (s : Layout n width c nE nM) (w : Tensor (Data s)) :=
  ReferenceInstantiation.cellData s.base.base.base (ReductionView.referenceData s.base s.model w)

private abbrev modelCell (s : Layout n width c nE nM) (w : Tensor (Data s)) :=
  ModelCandidate.cellData (modelLayout s) (ModelLink.modelData (modelLayout s) (modelView s w))

set_option maxHeartbeats 600000 in
private theorem domain_shared (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    (decodedData s w reps D count B).cert.params = (modelDecoded s w reps D count).cert.params := by
  let domain (v : Tensor (ShapeCandidate.Data (rowLayout s))) :=
    let t := (rowLayout s).rowShift.shift
    let z := RowActuators.shiftTable (rowLayout s) (ShapeCandidate.baseData (rowLayout s) v)
    (ShiftEnclosure.withParameters t z D.cert).params
  calc
    _ = domain (referenceCell s w) := by unfold ExtendedCertificateData.params; rfl
    _ = domain (modelCell s w) :=
      congrArg domain (ReductionView.cellData_eq s.base s.model w).symm
    _ = _ := by unfold ExtendedCertificateData.params; rfl

set_option maxHeartbeats 600000 in
private theorem period_shared (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    (decodedData s w reps D count B).cert.period = (modelDecoded s w reps D count).cert.period := by
  let a := s.base.base.base
  let r := ReductionAdjoint.reductionData s.base (root s w)
  let t := (rowLayout s).rowShift.shift
  let period (v : Tensor (ShapeCandidate.Data (rowLayout s))) :=
    ShapeValues.periodAt t (ShapeCandidate.shapeData (rowLayout s) v)
  calc
    _ = period (referenceCell s w) := by
      funext q
      exact AdjointLinks.period_withAffine t (LinkedInstantiation.freqTable a (ReductionCandidate.core a r))
        (ReductionCandidate.links a r) B.offset D q
    _ = period (modelCell s w) :=
      congrArg period (ReductionView.cellData_eq s.base s.model w).symm
    _ = _ := rfl

set_option maxHeartbeats 600000 in
private theorem inverse_shared (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    (decodedData s w reps D count B).model.periodInverse = (modelDecoded s w reps D count).model.periodInverse := by
  let d := decodedData s w reps D count B
  have h := (congrArg (fun x : CellLayerData (parameters s) (Fin c) nE nM => x.model.periodInverse)
    (model_installed s w reps D count B)).symm
  change d.model.periodInverse = InstanceModel.inversePeriod s.model (polynomialData s w) at h
  exact h

private theorem transport_period {P Q : Set (Fin k → ℝ)} {a b : (Fin k → ℝ) → ℝ}
    {i j e f : ℝ} (domain : P = Q) (period : a = b) (inverse : i = j) (tol : e = f)
    (checked : IsPeriodModel Q b j f) : IsPeriodModel P a i e := by
  subst Q b j f
  exact checked

set_option maxHeartbeats 600000 in
private theorem model_period_checked (s : Layout n width c nE nM) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (K : Fin n) :
    let m := modelDecoded s w.val reps D count
    IsPeriodModel m.cert.params m.cert.period m.model.periodInverse (m.modelErrors K).periodInverse := by
  let v := ModelLink.modelWitness (modelLayout s) s.weights s.forms (modes s) (modelPins s) (modelWitness s w)
  exact ModelCandidate.period_model (modelLayout s) v reps D count K

set_option maxHeartbeats 500000 in
private theorem modelError_view (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (K : Fin n) :
    ((modelDecoded s w reps D count).modelErrors K).periodInverse =
      (InstanceModel.errors s.model (polynomialData s w) K).periodInverse :=
  rfl

set_option maxHeartbeats 800000 in
/-- The original projected frequency and the installed polynomial errors
give the period tolerance on the cumulative reduction's parameter domain. -/
theorem period_model (s : Layout n width c nE nM) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    let d := decodedData s w.val reps D count B
    ∀ K : Fin n, IsPeriodModel d.cert.params d.cert.period d.model.periodInverse (d.modelErrors K).periodInverse := by
  intro d K
  let m := modelDecoded s w.val reps D count
  have tolerance : (d.modelErrors K).periodInverse = (m.modelErrors K).periodInverse :=
    (modelError_period s w.val reps D count B K).trans (modelError_view s w.val reps D count K).symm
  exact @transport_period (parameters s) d.cert.params m.cert.params
    d.cert.period m.cert.period d.model.periodInverse m.model.periodInverse
    (d.modelErrors K).periodInverse (m.modelErrors K).periodInverse
    (domain_shared s w.val reps D count B) (period_shared s w.val reps D count B)
    (inverse_shared s w.val reps D count B) tolerance (model_period_checked s w reps D count K)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction
