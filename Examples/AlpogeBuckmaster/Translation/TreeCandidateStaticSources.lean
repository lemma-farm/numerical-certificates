import Translation.TreeCandidateStaticCompiler
import Translation.TreeCandidateLeafProgram

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static.Plan
open NumericalCertificates Breakdown.CertCell
open CellCalculusRecord (FiniteLayout)
open Program
open private pair_eta from Translation.TreeCandidate
noncomputable section

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k} (p : Plan l)

/-- Interpret the fixed native projections on the decoded entry. -/
def realizedSources (cellView : Values P Q) (tree : Values P p.Data) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues) :
    LeafSources (p.realize w D same keys) (p.codes w D same keys) P where
  tree := tree
  cell K := cellView.pipeMaps (l.cellForm (K.cast (congrArg CellMesh.count same).symm))
  credit := by
    cases D with
    | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
        pinValues actuatorValues coercivity formCoercivity pinWeight =>
      dsimp at same
      subst mesh
      exact fun j => cellView.pipeMaps (l.patch j).credit

private theorem native_form (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (i : Fin n)
    (x y : CellCalculus.CellIndex (l.toLayout.mesh w) i (l.toLayout.layouts w i) (l.ports i) k) :
    let e := Equiv.cast (l.toLayout.cellIndex_eq w i)
    (l.fields w D same).cellForm i x y =
      read (l.cellForm i) w (pairCoord (l.cellRow i (e x)) (l.cellRow i (e y))) := rfl

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  CellCalculusRecord.FiniteLayout.withCharges CellCalculusRecord.FiniteLayout.decodeWithPins
  CellCalculusRecord.FiniteLayout.fields CellCalculusRecord.FiniteLayout.decode
  CellCalculusRecord.withPinProfiles Plan.realize
attribute [local irreducible] Program.read

set_option maxHeartbeats 450000 in
private theorem native_row (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (x : SignedTree.CellRow (l.decodeWithPins w D same) K) :
    let i : Fin n := K.cast (congrArg CellMesh.count same).symm
    let e := Equiv.cast (l.toLayout.cellIndex_eq w i)
    l.paperRow w D same K x =
      l.cellRow i (e ((l.fields w D same).paperRow (l.withCharges w D same) same K x)) := by
  dsimp only
  unfold CellCalculusRecord.FiniteLayout.paperRow
  with_unfolding_all rw [Equiv.trans_apply, Equiv.trans_apply]

set_option maxHeartbeats 800000 in
/-- The realized source views are the matrices of the same decoded cell and patch entries. -/
theorem realizedSources_agreement (cellView : Values P Q) (tree : Values P p.Data) (v : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh (read cellView v) = D.mesh)
    (keys : p.KeyValues) :
    (p.realizedSources cellView tree (read cellView v) D same keys).Agreement v := by
  constructor
  · intro K
    funext o
    let w := read cellView v
    let i : Fin n := K.cast (congrArg CellMesh.count same).symm
    let s := p.realize w D same keys
    let c := p.codes w D same keys
    let x := (s.cellRow K).symm (o 0)
    let y := (s.cellRow K).symm (o 1)
    have hx : s.cellRow K x = o 0 := (s.cellRow K).apply_symm_apply (o 0)
    have hy : s.cellRow K y = o 1 := (s.cellRow K).apply_symm_apply (o 1)
    change read (cellView.pipeMaps (l.cellForm i)) v o = _
    rw [read_pipeMaps, ← pair_eta o, ← hx, ← hy]
    change read (l.cellForm i) w (pairCoord (s.cellRow K x) (s.cellRow K y)) =
      (leafTables s (Packed.tables s c (read tree v))).cell K
        (pairCoord (s.cellRow K x) (s.cellRow K y))
    rw [Packed.cellFormWithPins_at l w D same s c (read tree v) K x y]
    let f := l.fields w D same
    let D' := l.withCharges w D same
    rw [show s.cellRow K = l.paperRow w D same K from rfl]
    with_unfolding_all rw [native_row (l := l) w D same K x, native_row (l := l) w D same K y]
    exact (native_form (l := l) w D same i (f.paperRow D' same K x) (f.paperRow D' same K y)).symm
  · cases D with
    | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
        pinValues actuatorValues coercivity formCoercivity pinWeight =>
      dsimp at same
      subst mesh
      intro j
      change read (cellView.pipeMaps (l.patch j).credit) v = _
      rw [read_pipeMaps]
      funext o
      rw [← pair_eta o]
      unfold Program.read
      rfl

end
end AlpogeBuckmaster.Translation.TreeCandidate.Static.Plan
