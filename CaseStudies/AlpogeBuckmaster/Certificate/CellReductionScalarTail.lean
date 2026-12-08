import Certificate.CellReductionJoin
import Certificate.InstanceScalarsProjection
import Certificate.ReductionScalarsStiff
import Certificate.ReductionDefectEnergyView
import Certificate.ReductionDefectRowsNative

namespace AlpogeBuckmaster.Translation.CellReduction.ScalarTail
open NumericalCertificates RealNode ComplexNode
open InstanceData.Reduction (Layout)

structure Blocks (s : Layout n width c e m) (P : TensorTy) (degree terms : ℕ) where
  caps : TensorMap [P] [Vec 2]
  heights : TensorMap [P] [Vec (ReductionDefectEnergy.m s.base + 2)]
  pairings : TensorMap [P] [ReductionActuatorPairing.Block s.base degree]
  rows : TensorMap [P] [Vec (DefectRowsPacked.width (ReductionDefectRowsPacked.rowCount s.base) terms)]

private def appendView (head : TensorMap [P] [CVec a]) (tail : TensorMap [P] [Vec b]) :
    TensorMap [P] [AppendBlock.Data a b] :=
  (head.pairMaps tail).pipeMaps (AdjointEnclosure.pack a b)

def scalarInput (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s]) :
    TensorMap [P] [ReductionScalars.Data s.base] :=
  input.pipeMaps (InstanceScalars.projection s)

def budgetInput (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
    (blocks : Blocks s P degree terms) : TensorMap [P] [ReductionScalarBudgets.Data s.base] :=
  appendView (scalarInput s input) blocks.caps

def energyInput (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
    (blocks : Blocks s P degree terms) : TensorMap [P] [ReductionDefectEnergy.Data s.base] :=
  appendView (budgetInput s input blocks) blocks.heights

def pairingInput (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
    (blocks : Blocks s P degree terms) : TensorMap [P] [ReductionDefectPairing.Data s.base degree] :=
  appendView (energyInput s input blocks) blocks.pairings

def rowsInput (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
    (blocks : Blocks s P degree terms) :
    TensorMap [P] [ReductionDefectRowsPacked.Data s.base degree (ReductionDefectRowsPacked.rowCount s.base) terms] :=
  appendView (pairingInput s input blocks) blocks.rows

/-- The inclusion check reads the same component caps as the pairing residual. -/
def actuatorPairingInput (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
    (blocks : Blocks s P degree terms) : TensorMap [P] [ReductionActuatorPairing.Data s.base degree] :=
  (pairingInput s input blocks).pipeMaps
    (ReductionActuatorPairing.pairingInput s.base degree (ReductionDefectPairing.reductionInput s.base))

abbrev RowsCertificate (s : Layout n width c e m) (degree terms : ℕ) :=
  ReductionDefectRowsPacked.nativeCertificate s.base (ReductionDefectEnergy.defectProgram s.base) degree terms

def withRows (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
    (blocks : Blocks s P degree terms) (parent : Certificate P T) :=
  join (identityView P) (rowsInput s input blocks) parent (RowsCertificate s degree terms)

def stiffOnly (s : ReductionAdjoint.Layout n) :
    Certificate (ReductionScalars.Data s) (ReductionScalars.Tests s) :=
  ⟨(ReductionScalars.certificate s).premise,
    ReductionStiffOffset.check s.base.base (ReductionScalarsStiff.reductionInput s)⟩

/-- The defect, normalized row, actuator pairing and stiff residuals read the
same scalar prefix. Tagged tests retain the original parent's query domain. -/
def certificate (s : Layout n width c e m) (input : TensorMap [P] [InstanceScalars.Data s])
    (blocks : Blocks s P degree terms) (parent : Certificate P T) :=
  join (identityView P) (scalarInput s input) (withRows s input blocks parent)
    (stiffOnly s.base)

end AlpogeBuckmaster.Translation.CellReduction.ScalarTail
