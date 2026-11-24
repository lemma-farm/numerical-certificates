import Translation.TreeCandidateStaticShape

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates SignedTree Breakdown.CertCell Breakdown.CertCell.CellCalculus
open CellCalculusRecord (FiniteLayout)
open Program
noncomputable section

namespace Plan
variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k} (p : Plan l)

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles Plan.realize
attribute [local irreducible] Compiler.Sources.certificate LeafSources.treeCertificate

private theorem source_tree (cellView : Values P Q) (tree : Values P p.Data) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues) :
    let a := Compiler.Sources.ofPaper (p.realizedSources cellView tree w D same keys)
    let b := p.sources cellView tree
    HEq a.tree b.tree := by
  rfl

private theorem source_cell (cellView : Values P Q) (tree : Values P p.Data) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues) :
    let a := Compiler.Sources.ofPaper (p.realizedSources cellView tree w D same keys)
    let b := p.sources cellView tree
    HEq a.cell b.cell := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp only at same
    subst mesh
    rfl

private theorem source_credit (cellView : Values P Q) (tree : Values P p.Data) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues) :
    let a := Compiler.Sources.ofPaper (p.realizedSources cellView tree w D same keys)
    let b := p.sources cellView tree
    HEq a.credit b.credit := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp only at same
    subst mesh
    rfl

/-- The native compiler and the dependent paper compiler generate the same DSL certificate. -/
theorem certificate_eq (cellView : Values P Q) (tree : Values P p.Data) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues) :
    p.certificate cellView tree = (p.realizedSources cellView tree w D same keys).treeCertificate := by
  unfold Plan.certificate
  let source := p.realizedSources cellView tree w D same keys
  let a := Compiler.Sources.ofPaper source
  let b := p.sources cellView tree
  have h := Compiler.Sources.certificate_heq (a := a) (b := b) (p.compiler_eq w D same keys)
    (source_tree p cellView tree w D same keys)
    (source_cell p cellView tree w D same keys)
    (source_credit p cellView tree w D same keys)
  have decoded : b.certificate = a.certificate := eq_of_heq h.symm
  exact decoded.trans (Compiler.Sources.ofPaper_certificate source)

attribute [local irreducible] Plan.certificate Region.Mem

set_option maxHeartbeats 650000 in
/-- A passing fixed program yields the signed-tree conditions on the decoded cell entry. -/
theorem conditions_of_witness (cellView : Values P Q) (tree : Values P p.Data)
    (v : (p.certificate cellView tree).witness) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh (read cellView v.val) = D.mesh) (keys : p.KeyValues) :
    TreeConditionsGiven (l.withCharges (read cellView v.val) D same) (l.decodeWithPins (read cellView v.val) D same)
      (Packed.entry (p.realize (read cellView v.val) D same keys) (p.codes (read cellView v.val) D same keys)
        (read tree v.val)) := by
  let w := read cellView v.val
  let a := p.realizedSources cellView tree w D same keys
  let Holds (c : Certificate P (Tests p.width)) := IncludedAt v.val c.premise c.conclusion
  let pass : a.treeCertificate.witness := ⟨v.val,
    Eq.mp (congrArg Holds (p.certificate_eq cellView tree w D same keys)) v.property⟩
  exact a.conditions_of_witness pass (p.realizedSources_agreement cellView tree v.val D same keys)

end Plan
end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
