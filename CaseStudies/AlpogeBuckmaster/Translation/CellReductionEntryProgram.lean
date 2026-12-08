import Translation.CellReductionJoinIff

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates
noncomputable section

/-- Each branch queries the same parent tensor with its own test signature. -/
structure EntryPrograms (P : TensorTy) where
  companionTests : List TensorTy
  entryTests : List TensorTy
  rowTests : List TensorTy
  eliminationTests : List TensorTy
  companions : Certificate P companionTests
  entries : Certificate P entryTests
  rows : Certificate P rowTests
  elimination : Certificate P eliminationTests

namespace EntryPrograms
variable (p : EntryPrograms P)

abbrev Tests := JointTests (JointTests p.companionTests p.entryTests)
  (JointTests p.rowTests p.eliminationTests)

private def entryPair : Certificate P (JointTests p.companionTests p.entryTests) :=
  join (identityView P) (identityView P) p.companions p.entries

private def rowPair : Certificate P (JointTests p.rowTests p.eliminationTests) :=
  join (identityView P) (identityView P) p.rows p.elimination

def certificate : Certificate P p.Tests :=
  join (identityView P) (identityView P) p.entryPair p.rowPair

def withParent (base : Certificate P tests) : Certificate P (JointTests tests p.Tests) :=
  join (identityView P) (identityView P) base p.certificate

/-- The entry suffix and its parent both pass on the original tensor. -/
theorem passParts (base : Certificate P tests) (w : (p.withParent base).witness) :
    IncludedAt w.val base.premise base.conclusion ∧
      IncludedAt w.val p.certificate.premise p.certificate.conclusion :=
  (join_included_iff (identityView P) (identityView P) base p.certificate w.val).1 w.property

variable (w : p.certificate.witness)

private def entryPairPass : p.entryPair.witness :=
  firstWitness (identityView P) (identityView P) p.entryPair p.rowPair w

private def rowPairPass : p.rowPair.witness :=
  lastWitness (identityView P) (identityView P) p.entryPair p.rowPair w

def companionsPass : p.companions.witness :=
  firstWitness (identityView P) (identityView P) p.companions p.entries (p.entryPairPass w)

def entriesPass : p.entries.witness :=
  lastWitness (identityView P) (identityView P) p.companions p.entries (p.entryPairPass w)

def rowsPass : p.rows.witness :=
  firstWitness (identityView P) (identityView P) p.rows p.elimination (p.rowPairPass w)

def eliminationPass : p.elimination.witness :=
  lastWitness (identityView P) (identityView P) p.rows p.elimination (p.rowPairPass w)


end EntryPrograms
end
end AlpogeBuckmaster.Translation.CellReduction
