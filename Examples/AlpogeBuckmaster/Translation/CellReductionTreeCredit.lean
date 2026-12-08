import Translation.CellReductionTreeProgram
import Translation.CellReductionCreditStatic
import Translation.TreeCandidateStatic

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates Breakdown.CertCell
open CellCalculusRecord (FiniteLayout project)
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 1200000

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} (p : TreeCandidate.Static.Plan l)
    (tree : TensorMap [P] [p.Data]) (credit : CellReductionCredit.StaticProgram l t g)
    (base : Certificate P tests)

variable (w : (withTreeCredit p tree credit base).witness)

theorem treeCredit_of_witness (D : CellLayerData k C e m) (same : l.toLayout.mesh w.val = D.mesh)
    (order : D.azimuthOrder = shift.rows.azimuthOrder) (mesh : IsCellMesh D.mesh) (keys : p.KeyValues) :
    let Q := l.withCharges w.val D same
    let R := l.decodeWithPins w.val D same
    let s := p.realize w.val D same keys
    let c := p.codes w.val D same keys
    let raw := TreeCandidate.Packed.tables s c (project tree w.val)
    TreeConditionsGiven Q R (TreeCandidate.decode s raw) ∧
      Nonempty (AlpogeBuckmaster.Translation.CellHypothesis.CreditChecks s raw) := by
  let cellTree := join (identityView P) (identityView P) base (p.certificate (identityView P) tree)
  let b := credit.baseWitness (identityView P) cellTree w
  let v := lastWitness (identityView P) (identityView P) base (p.certificate (identityView P) tree) b
  exact ⟨p.conditions_of_witness (identityView P) tree v D same keys,
    ⟨credit.checkedTree p (identityView P) tree cellTree w D same order keys mesh⟩⟩

end
end AlpogeBuckmaster.Translation.CellReduction
