import Certificate.ReductionScalarsStiff
import Translation.ReductionScalarsChecks
import Translation.ReductionScalarsCore
import Translation.ReductionStiffOffset

namespace AlpogeBuckmaster.Translation.ReductionScalarsStiff

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open ReductionAdjoint (Layout parameters)
noncomputable section

attribute [local irreducible] Region.Mem

private def retain {P : TensorTy} {S : List TensorTy} (base : Certificate P S) (check : Region P S)
    (w : (⟨base.premise, base.conclusion.inter check⟩ : Certificate P S).witness) : base.witness :=
  ⟨w.val, fun x pre => ((Region.inter_mem _ _ _ _).mp (w.property x pre)).1⟩

private theorem retain_value {P : TensorTy} {S : List TensorTy} (base : Certificate P S) (check : Region P S)
    (w : (⟨base.premise, base.conclusion.inter check⟩ : Certificate P S).witness) :
    (retain base check w).val = w.val := rfl

def baseWitness (s : Layout n) (w : (certificate s).witness) :
    (ReductionScalars.certificate s).witness :=
  retain (ReductionScalars.certificate s) (ReductionStiffOffset.check s.base.base (reductionInput s)) w

theorem baseWitness_value (s : Layout n) (w : (certificate s).witness) :
    (baseWitness s w).val = w.val :=
  retain_value (ReductionScalars.certificate s) (ReductionStiffOffset.check s.base.base (reductionInput s)) w

attribute [local irreducible] baseWitness

theorem reductionInput_read (s : Layout n) (w : Tensor (ReductionScalars.Data s)) :
    PotentialEntry.read (reductionInput s) w =
      ReductionAdjoint.reductionData s (ReductionScalars.baseData s w) := by
  simp only [reductionInput, PotentialEntry.read_pipe, ReductionStiffOffset.reductionView_read]
  rfl

private theorem shift_read (s : Layout n) (w : (certificate s).witness) :
    PotentialEntry.read (OffsetEnclosure.shiftInput s.base.base) (PotentialEntry.read (reductionInput s) w.val) =
      CertificateScalars.shiftTable (ReductionScalars.shape s) (ReductionScalars.shapeData s w.val) := by
  rw [reductionInput_read, ReductionStiffOffset.shiftInput_read, ReductionScalars.shapeData_eq]
  rfl

private theorem multiplier_affine (s : InstantiationCandidate.Layout n) (w : Tensor (ReductionCandidate.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (ReductionCandidate.parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (ReductionCandidate.parameters s))
    (q : Fin (ReductionCandidate.parameters s) → ℝ) (j : Fin (ReductionCandidate.parameters s)) :
    let c := ReductionCandidate.links s w
    (ReductionCandidate.decodedData s w reps D count B).cert.multiplier q j =
      AdjointLinks.multCentre c j + ∑ i, q i * AdjointLinks.multTangent c i j := by
  intro c
  let A := ReferenceInstantiation.dataWithPressure s (ReductionCandidate.reference s w) reps D count
    (InstantiationCandidate.decodePressure s (ReductionCandidate.core s w))
  let O := (ReductionCandidate.reduction s w B).offset
  exact AdjointLinks.multiplier_eq A c O q j

private theorem multiplier_shared (s : Layout n) (w : Tensor (ReductionScalars.Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s))
    (q : Fin (parameters s) → ℝ) (j : Fin (parameters s)) :
    let c := ReductionCandidate.links s.base.base (ReductionAdjoint.reductionData s (ReductionScalars.baseData s w))
    (ReductionScalars.decodedData s w reps D count B).cert.multiplier q j =
      AdjointLinks.multCentre c j + ∑ i, q i * AdjointLinks.multTangent c i j := by
  intro c
  change (ReductionScalars.coreData s w reps D count B).cert.multiplier q j = _
  rw [ReductionScalars.coreData_eq]
  exact multiplier_affine s.base.base (ReductionAdjoint.reductionData s (ReductionScalars.baseData s w)) reps
    (ReductionScalars.reductionAmbient s w D count) (ReductionScalars.reductionAmbient_count s w D count)
    (ReductionScalars.reductionEntries s w B) q j

private theorem installed_projections (s : RowActuators.Layout n) (w : Tensor (ShapeCandidate.Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (a : Tensor (ShiftEnclosure.Data s.rowShift.shift)) (same : a = CertificateScalars.shiftTable s w) :
    let t := s.rowShift.shift
    let d := (CertificateScalars.installData s w D).cert
    d.adjointSet = ShiftEnclosure.adjoints t ∧
    d.params = (ShiftEnclosure.withParameters t a d).params ∧
    d.frame = frameMatrix (Frame.decode (ShiftEnclosure.planes t a) 0) ∧
    d.scale = (fun i => ShiftEnclosure.packedEntry a (ShiftEnclosure.offScale t) i.val) ∧
    d.stiffOffset = ShiftEnclosure.packedEntry a 0 ScalarField.stiffOffset.column := by
  subst a
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def Holds (d : ExtendedCertificateData k) : Prop :=
  ∀ q ∈ d.params, Real.sqrt (∑ j ∈ d.adjointSetᶜ,
    (∑ i, d.frame i j * d.multiplier q i - d.scale j * q j)^2) ≤ d.stiffOffset

private def scalarShift (s : Layout n) (w : (certificate s).witness) :
    (ShiftEnclosure.certificate (ReductionScalars.shape s).rowShift.shift).witness :=
  CertificateScalars.shiftWitness (ReductionScalars.shape s) (ReductionScalars.scalarWitness s (baseWitness s w))

private theorem scalarShift_value (s : Layout n) (w : (certificate s).witness) :
    (scalarShift s w).val = CertificateScalars.shiftTable (ReductionScalars.shape s) (ReductionScalars.shapeData s w.val) := by
  let v := baseWitness s w
  let u := ReductionScalars.scalarWitness s v
  let sh := ReductionScalars.shape s
  have h : u.val = ReductionScalars.shapeData s v.val := ReductionScalars.scalarWitness_value s v
  have hw : v.val = w.val := baseWitness_value s w
  calc
    _ = CertificateScalars.shiftTable sh u.val := CertificateScalars.shiftWitness_value sh u
    _ = CertificateScalars.shiftTable sh (ReductionScalars.shapeData s v.val) :=
      congrArg (CertificateScalars.shiftTable sh) h
    _ = _ := congrArg (fun v => CertificateScalars.shiftTable sh (ReductionScalars.shapeData s v)) hw

private theorem stiff_check (s : Layout n) (w : (certificate s).witness)
    (x : Tuple Tensor (ReductionScalars.Tests s)) (h : ∀ o : Coord [], 0 < x.get .here o) :
    (ReductionStiffOffset.check s.base.base (reductionInput s)).Mem w.val x := by
  let base := ReductionScalars.certificate s
  let check := ReductionStiffOffset.check s.base.base (reductionInput s)
  have admitted : base.premise.Mem w.val x := ReductionScalars.premise_of_pos s w.val x h
  have valid : (base.conclusion.inter check).Mem w.val x := w.property x admitted
  exact ((Region.inter_mem base.conclusion check w.val x).mp valid).2

private theorem stiff_installed (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData (parameters s) C nE nM)
    (multiplier : ∀ (q : Fin (parameters s) → ℝ) (j : Fin (parameters s)), D.cert.multiplier q j =
      AdjointLinks.multCentre (ReductionCandidate.links s.base.base (PotentialEntry.read (reductionInput s) w.val)) j +
        ∑ i, q i * AdjointLinks.multTangent (ReductionCandidate.links s.base.base (PotentialEntry.read (reductionInput s) w.val)) i j) :
    Holds (CertificateScalars.installData (ReductionScalars.shape s) (ReductionScalars.shapeData s w.val) D).cert := by
  let a := scalarShift s w
  let d : ExtendedCertificateData (parameters s) :=
    (CertificateScalars.installData (ReductionScalars.shape s) (ReductionScalars.shapeData s w.val) D).cert
  have same : a.val =
      PotentialEntry.read (OffsetEnclosure.shiftInput s.base.base) (PotentialEntry.read (reductionInput s) w.val) :=
    (scalarShift_value s w).trans (shift_read s w).symm
  obtain ⟨adjoints, params, frame, scale, bound⟩ :=
    installed_projections (ReductionScalars.shape s) (ReductionScalars.shapeData s w.val) D a.val (scalarShift_value s w)
  have checked : Holds d :=
    ReductionStiffOffset.stiff_offset_of_checks s.base.base (reductionInput s) w.val a same
      (stiff_check s w) d adjoints params frame scale bound multiplier
  exact checked

/-- The packed stiff offset bound holds on the installed scalar data. -/
theorem stiff_offset (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let d := (ReductionScalars.decodedData s w.val reps D count B).cert
    Holds d := by
  exact stiff_installed s w (ReductionScalars.coreData s w.val reps D count B) (fun q j => by
    rw [reductionInput_read]
    exact multiplier_shared s w.val reps D count B q j)

end
end AlpogeBuckmaster.Translation.ReductionScalarsStiff
