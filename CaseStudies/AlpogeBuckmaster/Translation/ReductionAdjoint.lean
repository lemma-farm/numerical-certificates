import Certificate.ReductionAdjoint
import Translation.AdjointEnclosureCandidate
import Translation.FrozenEnclosureCandidate
import Translation.LinkedPotentials

namespace AlpogeBuckmaster.Translation.ReductionAdjoint
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem CertReduction MeasureTheory
open private one baseArgs_eval pull_mem from Translation.AppendBlock
open private potentials_admit from Translation.FrozenEnclosureCandidate
noncomputable section

abbrev parameters (s : Layout n) := LinkedPotentials.parameters s.base

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (FrozenEnclosureCandidate.CandidateData s.base) :=
  AdjointEnclosureCandidate.baseData (enclosure s) w

def baseWitness (s : Layout n) (w : (certificate s).witness) : (FrozenEnclosureCandidate.certificate s.base).witness :=
  AdjointEnclosureCandidate.baseWitness (enclosure s) (FrozenEnclosureCandidate.certificate s.base) (adjointInput s.base) w

def reductionData (s : Layout n) (w : Tensor (Data s)) : Tensor (ReductionCandidate.Data s.base.base) :=
  LinkedPotentials.baseData s.base (FrozenEnclosureCandidate.potentialData s.base (baseData s w))

def enclosureData (s : Layout n) (w : Tensor (Data s)) : Tensor (AdjointEnclosure.Data (enclosure s)) :=
  AdjointEnclosureCandidate.enclosureData (enclosure s) (adjointInput s.base) w

private theorem reductionAdjointInput_eval (s : InstantiationCandidate.Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    (reductionAdjointInput s).eval (.cons w .nil) =
      .cons (InstantiationCandidate.baseData s (ReductionCandidate.core s w)) .nil := by
  let v := ReductionCandidate.reference s w
  let b := ReductionCandidate.core s w
  have head : (AppendBlock.prefixMap (ReductionCandidate.width s) (ReductionCandidate.linksWidth s)).eval
      (.cons w .nil) = .cons v .nil := one _
  have reference : (ReferenceInstantiation.baseInput s).eval (.cons v .nil) = .cons b .nil := one _
  rw [reductionAdjointInput]
  erw [TensorMap.pipeMaps_eval,head,TensorMap.pipeMaps_eval,reference]
  exact one _

private theorem adjointInput_eval (s : LinkedPotentials.Layout n)
    (w : Tensor (FrozenEnclosureCandidate.CandidateData s)) :
    let v := LinkedPotentials.baseData s (FrozenEnclosureCandidate.potentialData s w)
    (adjointInput s).eval (.cons w .nil) =
      .cons (InstantiationCandidate.baseData s.base (ReductionCandidate.core s.base v)) .nil := by
  intro v
  let p := FrozenEnclosureCandidate.potentialData s w
  have hp : (AppendBlock.prefixMap (FrozenEnclosureCandidate.potentialsWidth s)
    (FrozenEnclosureCandidate.blockWidth s.base)).eval (.cons w .nil) = .cons p .nil := one _
  have hv : (AppendBlock.prefixMap (LinkedPotentials.width s) s.extraWidth).eval (.cons p .nil) = .cons v .nil := one _
  rw [adjointInput]
  erw [TensorMap.pipeMaps_eval,hp,TensorMap.pipeMaps_eval,hv]
  exact reductionAdjointInput_eval s.base v

theorem enclosure_base (s : Layout n) (w : Tensor (Data s)) :
    AdjointEnclosure.baseData (enclosure s) (enclosureData s w) =
      InstantiationCandidate.baseData s.base.base (ReductionCandidate.core s.base.base (reductionData s w)) := by
  exact (AdjointEnclosureCandidate.enclosure_base (enclosure s) (a := width s) (adjointInput s.base) w).trans
    (congrArg (fun ts : Tuple Tensor [AdjointCandidate.Data s.base.base.base] => ts.get .here)
      (adjointInput_eval s.base (baseData s w)))

attribute [local irreducible] Region.Mem

theorem positive_premise (s : Layout n) (w : Tensor (Data s))
    (xs : Tuple Tensor (Tests s)) (positive : ∀ o : Coord [], 0 < xs.get .here o) :
    (FrozenEnclosureCandidate.certificate s.base).premise.Mem (baseData s w) xs := by
  let p := FrozenEnclosureCandidate.potentialData s.base (baseData s w)
  have hp := potentials_admit s.base p xs positive
  exact (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := FrozenEnclosureCandidate.potentialsWidth s.base)
    (b := FrozenEnclosureCandidate.blockWidth s.base.base) (baseData s w) xs)).mpr hp

/-- The adjoint witness here is a projection of the single reduction candidate. -/
def enclosureWitness (s : Layout n) (w : (certificate s).witness) :
    (AdjointEnclosure.certificate (enclosure s)).witness := by
  let v := baseWitness s w
  let p := FrozenEnclosureCandidate.potentialWitness s.base v
  let b := LinkedPotentials.baseWitness s.base p
  let r := AppendBlock.baseWitness (ReferenceInstantiation.certificate s.base.base)
    (AdjointLinks.coefficientBlock (parameters s)) b
  let field := InstantiationCandidate.baseWitness s.base.base (ReferenceInstantiation.baseWitness s.base.base r)
  refine AdjointEnclosureCandidate.enclosureWitness (enclosure s) (FrozenEnclosureCandidate.certificate s.base)
    (adjointInput s.base) w field ?_ (positive_premise s w.val)
  exact (enclosure_base s w.val).symm.trans (AdjointEnclosureCandidate.enclosure_base _ _ _)

def ambientData (s : Layout n) (w : Tensor (Data s)) (D : CellLayerData (parameters s) C nE nM) :
    CellLayerData (parameters s) C nE nM :=
  let ζ := enclosureData s w
  {D with cert := {D.cert with
    adjointL2 := fun i => AdjointEnclosure.adjointL2 (enclosure s) ζ (vecCoord i)
    adjointQuad := fun i => AdjointEnclosure.adjointQuad (enclosure s) ζ (vecCoord i)}}

private def withQuad (s : Layout n) (w : Tensor (Data s)) (B : ReductionEntries (parameters s)) :
    ReductionEntries (parameters s) :=
  {B with adjointQuad := AdjointEnclosure.quadraticNumbers (enclosure s) (enclosureData s w)}

def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :=
  FrozenEnclosureCandidate.decodedData s.base (baseData s w) reps (ambientData s w D) count (withQuad s w B)

def instanceData (s : Layout n) (w : Tensor (Data s)) (X : Instance.InstanceData (parameters s) C nE nM) :=
  FrozenEnclosureCandidate.instanceData s.base (baseData s w) X

def numbers (s : Layout n) (w : Tensor (Data s)) (N : CoerciveNumbers) :=
  FrozenEnclosureCandidate.numbers s.base (baseData s w) N

def reduction (s : Layout n) (w : Tensor (Data s)) (B : ReductionEntries (parameters s)) :
    ReductionEntries (parameters s) :=
  FrozenEnclosureCandidate.reduction s.base (baseData s w) (withQuad s w B)

structure Checks (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries k) : Prop where
  base : FrozenEnclosureCandidate.Checks D X N B
  adjoint_quadratic : AdjointQuadraticBounded D.cert B.adjointQuad
  adjoint_l2 : ∀ j ∈ D.cert.adjointSet, ∀ q ∈ D.cert.params, ∀ σ,
    (∫⁻ y, ENNReal.ofReal (‖D.cert.adjoint j q σ y‖ ^ 2)) ≤ ENNReal.ofReal (D.cert.adjointL2 j ^ 2)
  adjointL2_nonneg : ∀ j ∈ D.cert.adjointSet, 0 ≤ D.cert.adjointL2 j

set_option maxHeartbeats 1800000 in
/-- The adjoint bounds, exact links and nested given shape all hold on the
same decoded paper data. All coefficient tables come from the single witness. -/
theorem checks_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData (parameters s) C nE nM) (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) :
    Checks (decodedData s w.val reps D count B) (instanceData s w.val X) (numbers s w.val N) (reduction s w.val B) := by
  let v := reductionData s w.val
  let F := ReferenceInstantiation.shape s.base.base (ReductionCandidate.reference s.base.base v)
  have base := FrozenEnclosureCandidate.checks_of_witness regularity agree s.base (baseWitness s w) reps
    (ambientData s w.val D) count X N (withQuad s w.val B)
  let fresh := enclosureWitness s w
  have quad := AdjointEnclosure.adjointQuadraticBounded_of_witness agree (enclosure s) fresh reps D count F
  have l2 := AdjointEnclosure.adjoint_l2 agree (enclosure s) fresh reps D count F
  have same : AdjointEnclosure.baseData (enclosure s) fresh.val =
      InstantiationCandidate.baseData s.base.base (ReductionCandidate.core s.base.base v) := enclosure_base s w.val
  simp only [AdjointEnclosure.decodedData,same] at quad l2
  exact ⟨base, ⟨quad.sizeNum_nonneg,quad.size_bound,quad.coeff_le⟩,l2.1,l2.2⟩

/-- Validity of the joint finite certificate supplies the decoded records
with the azimuth, given shape and all nine outer reduction conditions. -/
theorem exists_checks_of_valid
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (X : Instance.InstanceData (parameters s) C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries (parameters s)) (valid : (certificate s).Valid) :
    ∃ (d : CellLayerData (parameters s) C nE nM) (x : Instance.InstanceData (parameters s) C nE nM)
      (ν : CoerciveNumbers) (b : ReductionEntries (parameters s)), Checks d x ν b := by
  obtain ⟨data,passes⟩ := valid
  exact ⟨_,_,_,_,checks_of_witness regularity agree s ⟨data,passes⟩ reps D count X N B⟩

end
end AlpogeBuckmaster.Translation.ReductionAdjoint
