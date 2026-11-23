import Translation.TreeCandidateCertificate
import Translation.TreeCandidateGaugeNative
import Translation.TreeCandidateGlobalProgram

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode Breakdown.CertCell
open CellReduction (JointTests join identityView firstWitness lastWitness)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {s : Layout R} {c : Packed.Codes s}

abbrev RowTests (width : ℕ) := JointTests (Tests width) (Tests width)
abbrev SignedTreeTests (width : ℕ) := JointTests (Tests width) (RowTests width)

structure FullPrograms (P Q : TensorTy) (s : Layout R) (c : Packed.Codes s) (cellTests : List TensorTy) where
  leaves : LeafSources s c P
  cellView : Values P Q
  cell : Certificate Q cellTests
  kappa : Fin k → Fin s.slaved
  zeta : Fin k → Fin s.free
  globalScalars : Packed.GlobalScalars P
  gauge : TreeCandidateGaugeProgram.Layout P s c

variable (p : FullPrograms P Q s c cellTests)

attribute [local irreducible] CellReduction.join

def FullPrograms.gaugeLayout : TreeCandidateGaugeProgram.Layout P s c :=
  { p.gauge with tree := p.leaves.tree, cell := p.leaves.cell }

def FullPrograms.globalCertificate : Certificate P (Tests s.width) :=
  Packed.globalCertificate s c p.leaves.tree p.kappa p.zeta p.globalScalars

def FullPrograms.gaugeCertificate : Certificate P (Tests s.width) :=
  TreeCandidateGaugeProgram.certificate (TreeCandidateGaugeProgram.withPackedRows p.gaugeLayout)

def FullPrograms.rowCertificate : Certificate P (RowTests s.width) :=
  join (identityView P) (identityView P) p.globalCertificate p.gaugeCertificate

def FullPrograms.signedTreeCertificate : Certificate P (SignedTreeTests s.width) :=
  join (identityView P) (identityView P) p.leaves.treeCertificate p.rowCertificate

/-- Cell, enclosure, global and gauge checks all use fixed views of one payload. -/
def FullPrograms.certificate : Certificate P (JointTests cellTests (SignedTreeTests s.width)) :=
  join p.cellView (identityView P) p.cell p.signedTreeCertificate

def FullPrograms.cellWitness (w : p.certificate.witness) : p.cell.witness :=
  firstWitness p.cellView (identityView P) p.cell p.signedTreeCertificate w

private def FullPrograms.signedTreeWitness (w : p.certificate.witness) : p.signedTreeCertificate.witness :=
  lastWitness p.cellView (identityView P) p.cell p.signedTreeCertificate w

def FullPrograms.treeWitness (w : p.certificate.witness) : p.leaves.treeCertificate.witness :=
  firstWitness (identityView P) (identityView P) p.leaves.treeCertificate p.rowCertificate (p.signedTreeWitness w)

private def FullPrograms.rowWitness (w : p.certificate.witness) : p.rowCertificate.witness :=
  lastWitness (identityView P) (identityView P) p.leaves.treeCertificate p.rowCertificate (p.signedTreeWitness w)

def FullPrograms.globalWitness (w : p.certificate.witness) : p.globalCertificate.witness :=
  firstWitness (identityView P) (identityView P) p.globalCertificate p.gaugeCertificate (p.rowWitness w)

def FullPrograms.gaugeWitness (w : p.certificate.witness) : p.gaugeCertificate.witness :=
  lastWitness (identityView P) (identityView P) p.globalCertificate p.gaugeCertificate (p.rowWitness w)

theorem FullPrograms.treeConditions (w : p.certificate.witness) (agree : p.leaves.Agreement w.val) :
    TreeConditionsGiven D R (Packed.entry s c (read p.leaves.tree w.val)) :=
  p.leaves.conditions_of_witness (p.treeWitness w) agree

attribute [local irreducible] TreeRowConditions.GlobalPasses

set_option maxHeartbeats 450000 in
theorem FullPrograms.globalChecks (w : p.certificate.witness) :
    TreeRowConditions.GlobalPasses (p.leaves.decoded w.val).global
      (Packed.kappaAddress s p.kappa) (Packed.zetaAddress s p.zeta)
      (Packed.scalarValue p.globalScalars.coercivity w.val)
      (Packed.scalarValue p.globalScalars.multiplierWeight w.val)
      (Packed.scalarValue p.globalScalars.pinWeight w.val)
      (Packed.scalarValue p.globalScalars.error w.val) := by
  let z := p.globalWitness w
  have h := Packed.global_of_witness s c p.leaves.tree p.kappa p.zeta p.globalScalars z
  have same : z.val = w.val := rfl
  rw [same] at h
  exact h

set_option maxHeartbeats 650000 in
theorem FullPrograms.keyChecks (w : p.certificate.witness)
    (rows : TreeRowConditions.RowLayout s (p.leaves.decoded w.val))
    (address : ∀ K, Fin (p.gaugeLayout.variableCount K) → Fin s.keys)
    (unique : Function.Injective s.dictionary)
    (key : ∀ K a, s.dictionary (address K (p.gaugeLayout.variableRow K a)) = TreeGauge.rowKey R ⟨K,a⟩)
    (agree : p.leaves.Agreement w.val)
    (links : TreeCandidateGaugeProgram.Projections (TreeCandidateGaugeProgram.withPackedRows p.gaugeLayout)
      w.val (TreeCandidateGaugeProgram.nativeKernelTables p.gaugeLayout w.val address)) :
    let T := Packed.entry s c (read p.leaves.tree w.val)
    let W := TreeRowConditions.decodeRows s (p.leaves.decoded w.val) rows
    T.GaugeKeyConditions ∧ T.RealKeyConditions ∧ T.GaugeRowTransport W.rowVec := by
  have cell K (a b : SignedTree.CellRow R K) :
      read (p.gaugeLayout.cell K) w.val (pairCoord (s.cellRow K a) (s.cellRow K b)) = R.cellForm K a b :=
    (congrFun (agree.cell K) (pairCoord (s.cellRow K a) (s.cellRow K b))).trans
      ((leafTables_matches s (p.leaves.decoded w.val)).cell K a b)
  exact TreeCandidateGaugeProgram.keyConditions_on_packedRows p.gaugeLayout (p.gaugeWitness w)
    rows address unique key cell links

end
end AlpogeBuckmaster.Translation.TreeCandidate.Program
