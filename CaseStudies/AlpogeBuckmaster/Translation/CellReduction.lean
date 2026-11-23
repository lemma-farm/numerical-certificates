import Certificate.CellReduction
import Translation.CellReductionJoin
import Translation.InstanceScalars
import Translation.CellCalculusRecordReduction

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem
open InstanceData.Reduction (Layout)
noncomputable section

private theorem read_pipe (u : TensorMap [P] [A]) (v : TensorMap [A] [B]) (w : Tensor P) :
    read (u.pipeMaps v) w = read v (read u w) := PotentialEntry.read_pipe u v w

@[simp] theorem read_identity (w : Tensor P) : read (identityView P) w = w := rfl

def Programs.leafChargeWitness (a : Programs P n k) (w : a.certificate.witness) : a.leafCharge.witness :=
  firstWitness _ _ _ _ w

def Programs.basisBoxWitness (a : Programs P n k) (w : a.certificate.witness) : a.basisBox.witness :=
  lastWitness _ _ _ _ w

def Programs.leafWitness (a : Programs P n k) (w : a.certificate.witness) : a.leafCertificate.witness :=
  firstWitness _ _ _ _ (a.leafChargeWitness w)

def Programs.chargeWitness (a : Programs P n k) (w : a.certificate.witness) : a.chargeCertificate.witness :=
  lastWitness _ _ _ _ (a.leafChargeWitness w)

def Programs.basisWitness (a : Programs P n k) (w : a.certificate.witness) : a.basisCertificate.witness :=
  firstWitness _ _ _ _ (a.basisBoxWitness w)

def Programs.boxWitness (a : Programs P n k) (w : a.certificate.witness) : a.boxCertificate.witness :=
  lastWitness _ _ _ _ (a.basisBoxWitness w)

/-- Each relation is checked on the same packed cell tensor. -/
structure Programs.Checked (a : Programs P n k) (w : Tensor P) : Prop where
  leaf : IncludedAt w a.leafCertificate.premise a.leafCertificate.conclusion
  charge : IncludedAt w a.chargeCertificate.premise a.chargeCertificate.conclusion
  basis : IncludedAt w a.basisCertificate.premise a.basisCertificate.conclusion
  box : IncludedAt w a.boxCertificate.premise a.boxCertificate.conclusion

theorem Programs.checked (a : Programs P n k) (w : a.certificate.witness) : a.Checked w.val :=
  ⟨(a.leafWitness w).property, (a.chargeWitness w).property,
    (a.basisWitness w).property, (a.boxWitness w).property⟩

variable {n width c e m extra : ℕ} {s : Layout n width c e m}
variable {cells : Programs (Data s extra) n (InstanceData.Reduction.parameters s)}

def instanceWitness (w : (certificate s extra cells).witness) : (InstanceScalars.certificate s).witness :=
  firstWitness _ _ _ _ w

def cellWitness (w : (certificate s extra cells).witness) : cells.certificate.witness :=
  lastWitness _ _ _ _ w

def reductionWitness (w : (certificate s extra cells).witness) : (InstanceData.Reduction.certificate s).witness :=
  InstanceScalars.instanceWitness s (instanceWitness w)

theorem instanceWitness_val (w : (certificate s extra cells).witness) :
    (instanceWitness w).val = read (instanceInput s extra) w.val := rfl

theorem instanceReductionInput_eq (w : (InstanceScalars.certificate s).witness) :
    read (instanceReductionInput s) w.val = (InstanceScalars.instanceWitness s w).val := by
  let a := InstanceScalars.baseWidth s
  let b := ActuatorEnergyCandidate.arity (InstanceScalars.shape s)
  let first : TensorMap [InstanceScalars.Data s] [AppendBlock.Data a b] := AppendBlock.prefixMap (a+b) 8
  let last : TensorMap [AppendBlock.Data a b] [InstanceData.Reduction.Data s] := AppendBlock.prefixMap a b
  exact read_pipe first last w.val

theorem reductionWitness_val (w : (certificate s extra cells).witness) :
    (reductionWitness w).val = read (reductionInput s extra) w.val := by
  rw [reductionInput, read_pipe, ← instanceWitness_val w, instanceReductionInput_eq]
  rfl

theorem checked_of_witness (w : (certificate s extra cells).witness) : cells.Checked w.val :=
  cells.checked (cellWitness w)

attribute [local irreducible] certificate InstanceScalars.certificate InstanceData.Reduction.certificate

theorem exists_checked_of_valid (h : (certificate s extra cells).Valid) :
    ∃ w : Tensor (Data s extra),
      IncludedAt (read (instanceInput s extra) w) (InstanceScalars.certificate s).premise
        (InstanceScalars.certificate s).conclusion ∧ cells.Checked w := by
  obtain ⟨w, good⟩ := h
  let v : (certificate s extra cells).witness := ⟨w, good⟩
  have prior := (instanceWitness v).property
  rw [instanceWitness_val] at prior
  exact ⟨w, prior, checked_of_witness v⟩

def rowInput (s : Layout n width c e m) (extra : ℕ) :
    TensorMap [Data s extra] [RowShift.Data (InstanceData.Reduction.rowLayout s).rowShift] :=
  (reductionInput s extra).pipeMaps (CellCalculusRecord.reductionRowView s)

theorem rowInput_eval (w : (certificate s extra cells).witness) :
    read (rowInput s extra) w.val =
      PotentialEntry.read (CellCalculusRecord.reductionRowView s) (reductionWitness w).val := by
  rw [rowInput, read_pipe, reductionWitness_val]
  rfl

theorem geometry_of_witness (w : (certificate s extra cells).witness)
    (degrees : CellCalculusLayout.positiveDegrees (InstanceData.Reduction.rowLayout s).rowShift) :
    CellCalculusLayout.Geometry (InstanceData.Reduction.rowLayout s).rowShift
      (read (rowInput s extra) w.val) := by
  rw [rowInput_eval w]
  exact CellCalculusRecord.reduction_geometry s (reductionWitness w) degrees

theorem instance_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (w : (certificate s extra cells).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (InstanceData.Reduction.parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (N : CoerciveNumbers) (B : ReductionEntries (InstanceData.Reduction.parameters s)) :
    let u := read (reductionInput s extra) w.val
    let d := InstanceData.Reduction.decodedData s u reps D count B
    let X := InstanceData.Reduction.instanceData s u
    (ReductionAdjoint.Checks d X (ReductionAdjoint.numbers s.base (InstanceData.Reduction.root s u) N)
      (ReductionAdjoint.reduction s.base (InstanceData.Reduction.root s u) B) ∧
      Instance.IsInstanceEntry d X ∧ Bridge.IsModeClass d.cert.symmetries d.azimuthOrder) ∧
      cells.Checked w.val := by
  intro u d X
  refine ⟨?_, checked_of_witness w⟩
  have checked := InstanceData.Reduction.instance_of_witness regularity agree s (reductionWitness w) reps D count N B
  change ReductionAdjoint.Checks (InstanceData.Reduction.decodedData s u reps D count B) _ _ _ ∧ _ ∧ _
  unfold u
  rw [← reductionWitness_val w]
  exact checked

end
end AlpogeBuckmaster.Translation.CellReduction
