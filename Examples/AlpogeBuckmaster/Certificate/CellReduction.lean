import Certificate.CellReductionJoin
import Certificate.InstanceScalars
import Certificate.CellLeafCandidate
import Certificate.CellChargeBound
import Certificate.CellBasisCandidate

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode EnergyLeaf
open InstanceData.Reduction (Layout)

structure ChargeFields (P : TensorTy) where
  shift : ShiftEnclosure.Layout
  reference : TensorMap [P] [ShiftEnclosure.Data shift]
  hessian : TensorMap [P,R0,Vec 3] [DefectFields.H3]
  meanCoefficient : TensorMap [P,R0,R0] [ComplexNode.CMat 3 3]

structure BasisFields (P : TensorTy) (n : ℕ) where
  degree : Fin n → ℕ
  radial : (K : Fin n) → TensorMap [P] [BasisCoefficients (degree K)]
  height : (K : Fin n) → TensorMap [P] [BasisCoefficients (degree K)]

structure Programs (P : TensorTy) (n k : ℕ) where
  leaf : CellLeaf.Layout P n
  domain : Region P [Vec k]
  source : CellLeaf.CandidateSources leaf k
  chargeFields : ChargeFields P
  box : CellBoxReplay.Layout P leaf.mesh
  basisFields : BasisFields P n

def Programs.charge (a : Programs P n k) : CellChargeBound.Layout P n :=
  ⟨a.leaf.mesh, a.source.walls, a.source.charges, a.chargeFields.shift,
    a.chargeFields.reference, a.chargeFields.hessian, a.chargeFields.meanCoefficient⟩

def Programs.basis (a : Programs P n k) : CellBasisCandidate.Layout P n :=
  ⟨a.leaf.mesh, a.box.walls, a.basisFields.degree, a.basisFields.radial, a.basisFields.height⟩

def Programs.leafCertificate (a : Programs P n k) := CellLeaf.certificate a.leaf a.domain a.source
def Programs.chargeCertificate (a : Programs P n k) := CellChargeBound.certificate a.charge
def Programs.basisCertificate (a : Programs P n k) := CellBasisCandidate.certificate a.basis
def Programs.boxCertificate (a : Programs P n k) :=
  CellBoxReplay.certificate a.box (fun K i => (a.leaf.field K i).penalties)

abbrev LeafChargeTests (k : ℕ) := JointTests (CellLeafProgram.Tests k) CellChargeBound.Tests
abbrev BasisBoxTests := JointTests [R0] CellBoxReplay.Inputs
abbrev CellTests (k : ℕ) := JointTests (LeafChargeTests k) BasisBoxTests

def Programs.leafCharge (a : Programs P n k) : Certificate P (LeafChargeTests k) :=
  join (identityView P) (identityView P) a.leafCertificate a.chargeCertificate

def Programs.basisBox (a : Programs P n k) : Certificate P BasisBoxTests :=
  join (identityView P) (identityView P) a.basisCertificate a.boxCertificate

def Programs.certificate (a : Programs P n k) : Certificate P (CellTests k) :=
  join (identityView P) (identityView P) a.leafCharge a.basisBox

abbrev instanceWidth (s : Layout n width c e m) := (InstanceScalars.Data s).shape.head!
abbrev Data (s : Layout n width c e m) (extra : ℕ) := AppendBlock.Data (instanceWidth s) extra

def instanceInput (s : Layout n width c e m) (extra : ℕ) : TensorMap [Data s extra] [InstanceScalars.Data s] :=
  AppendBlock.prefixMap (instanceWidth s) extra

def instanceReductionInput (s : Layout n width c e m) :
    TensorMap [InstanceScalars.Data s] [InstanceData.Reduction.Data s] :=
  let a := InstanceScalars.baseWidth s
  let energy := ActuatorEnergyCandidate.arity (InstanceScalars.shape s)
  (AppendBlock.prefixMap (a+energy) 8).pipeMaps (AppendBlock.prefixMap a energy)

def reductionInput (s : Layout n width c e m) (extra : ℕ) :
    TensorMap [Data s extra] [InstanceData.Reduction.Data s] :=
  (instanceInput s extra).pipeMaps (instanceReductionInput s)

abbrev Tests (s : Layout n width c e m) :=
  JointTests (InstanceData.Reduction.Tests s) (CellTests (LinkedPotentials.parameters s.base.base))

/-- Append the cell tables to the full instance and scalar prefix. Every
cell program reads the resulting tensor, and the instance reads its prefix. -/
def certificate (s : Layout n width c e m) (extra : ℕ)
    (cells : Programs (Data s extra) n (LinkedPotentials.parameters s.base.base)) :
    Certificate (Data s extra) (Tests s) :=
  join (instanceInput s extra) (identityView (Data s extra)) (InstanceScalars.certificate s) cells.certificate

end AlpogeBuckmaster.Translation.CellReduction
