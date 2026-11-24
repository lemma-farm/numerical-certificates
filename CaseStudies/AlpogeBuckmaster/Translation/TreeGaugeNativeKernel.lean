import Translation.TreeGaugeNativeKernelInputs

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open TreeCandidate TreeCandidate.Static TreeCandidate.Program
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidateGaugeProgram (treeAt kernelLayout)
open private partMap from Translation.TreeCandidateGaugeProgram
open TreeGauge (KernelTables CellVariable)
open private fullQueries slavedQueries deletedCode from Translation.TreeGaugeNativeLayout
open private paperAddress paperAssessment nativeFull nativeSlaved form_link row_link
  from Translation.TreeGaugeNativeKernelInputs
open private gatherOn gatherOn_read cellMap creditMap variableMap conjugateMap
  from Translation.TreeGaugeDirectionMaps
open private complex_ext from Translation.TreeGaugeDirectionLinks
open private embed_cell embed_credit from Translation.TreeCandidateStaticAddresses
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles CellCalculusLayout.layout CellCalculusLayout.modeLayout

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
  {p : Static.Plan l} {q : KeyTable P shift p.keys} (a : NativeLayout p q)
  (tree : Values P p.Data) (v : (a.withDictionary tree).witness)
  (D : CellLayerData k C e m) (same : l.toLayout.mesh v.val = D.mesh)

local notation "B" => a.asPaper v.val D same tree
local notation "D₀" => l.withCharges v.val D same
local notation "R₀" => l.decodeWithPins v.val D same
local notation "T₀" => treeAt B v.val
local notation "keyVals" => q.values l v.val p D same
local notation "S" => p.realize v.val D same keyVals
local notation "C" => p.codes v.val D same keyVals

local notation "full" => fullQueries a (datumKeyColumn l) tree
local notation "slave" => slavedQueries a (datumKeyColumn l) tree
local notation "addresses" => paperAddress a tree v D same
local notation "overlay" => withDirectionQueries B full slave addresses

local notation "directions" => Queries.complexDirection full tree p.gauge p.ends

private theorem cellDirectionView (K : Fin D.mesh.count) :
    (B).direction K = (a.views tree).direction (TreeRowNative.nativeCell l v.val D same K) := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh v.val = mesh at same
    subst mesh
    rfl

set_option maxHeartbeats 240000 in
private theorem nativeCellDirection (K : Fin D.mesh.count) :
    (overlay).direction K = (B).direction K := by
  change cellMap B full K = _
  unfold cellMap
  rw [a.asPaper_tree tree v D same, cellDirectionView a tree v D same K]
  exact congrArg (fun r : Fin ((S).rows K) → Fin l.embeddingCount => gatherOn tree directions r id)
    (funext (embed_cell (l := l) v.val same K))

private def creditAddress (w : Tensor P) (D : CellLayerData k X e m)
    (same : l.toLayout.mesh w = D.mesh) (j : Fin (l.decodeWithPins w D same).creditCount)
    (i : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) : Fin l.embeddingCount :=
  let j' := Packed.creditIndex l w D same j
  let i' := i.cast (congrArg Bridge.CreditPatch.dataCount (Packed.creditPatchWithPins_at l w D same j))
  l.embeddingRow ⟨l.creditOwner j' i',.inl (.inl (l.creditCoord j' i'))⟩

private theorem creditDirectionView (j : Fin (R₀).creditCount) :
    (B).credit j = gatherOn tree directions (creditAddress (l := l) v.val D same j) id := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh v.val = mesh at same
    subst mesh
    rfl

set_option maxHeartbeats 240000 in
private theorem nativeCreditDirection (j : Fin (R₀).creditCount) :
    (overlay).credit j = (B).credit j := by
  change creditMap B full j = _
  unfold creditMap
  rw [a.asPaper_tree tree v D same, creditDirectionView a tree v D same j]
  exact congrArg (fun r : Fin ((R₀).creditPatch j).dataCount → Fin l.embeddingCount =>
      gatherOn tree directions r id)
    (funext (embed_credit (l := l) v.val D same j))

private def variableAddress (K : Fin D.mesh.count) (i : Fin ((B).variableCount K)) : Fin l.embeddingCount :=
  l.embeddingRow ⟨TreeRowNative.nativeCell l v.val D same K,
    .inl (.inl (TreeRowNative.datumEquiv l v.val D same K (((B).variableRow K).symm i)))⟩

set_option maxHeartbeats 260000 in
private theorem variableDirectionView (K : Fin D.mesh.count) :
    (B).variableDirection K = gatherOn tree directions (variableAddress a tree v D same K) id := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh v.val = mesh at same
    subst mesh
    let e := TreeRowNative.datumEquiv l v.val _ rfl K
    apply congrArg (fun r : Fin (a.variableCount K) → Fin l.embeddingCount =>
      gatherOn tree ((fullQueries a (datumKeyColumn l) tree).complexDirection tree p.gauge p.ends) r id)
    funext i
    change l.embeddingRow ⟨K,.inl (.inl ((a.variableRow K).symm i))⟩ =
      l.embeddingRow ⟨K,.inl (.inl (e ((e.trans (a.variableRow K)).symm i)))⟩
    rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]

set_option maxHeartbeats 125000 in
private theorem nativeVariableDirection (K : Fin D.mesh.count) :
    read ((overlay).variableDirection K) v.val = read ((B).variableDirection K) v.val := by
  apply complex_ext
  intro i j
  let paperRow (i : Fin ((B).variableCount K)) : Fin l.embeddingCount :=
    l.paperEmbedding v.val D same ⟨K,.inl (.inl (((B).variableRow K).symm i))⟩
  let nativeRow := variableAddress a tree v D same K
  let paperTree : Values P p.Data := (B).tree
  have row := TreeRowNative.datum_embedding l v.val D same K (((B).variableRow K).symm i)
  have left := gatherOn_read paperTree (Queries.complexDirection full paperTree p.gauge p.ends)
    paperRow id v.val i j
  have sameTree := congrArg
    (fun t => read (Queries.complexDirection full t p.gauge p.ends) v.val (pairCoord (paperRow i) j))
    (a.asPaper_tree tree v D same)
  have sameRow := congrArg (fun r => read directions v.val (pairCoord r j)) row
  have right := gatherOn_read tree directions nativeRow id v.val i j
  have view := congrArg (fun m => read m v.val (pairCoord i j))
    (variableDirectionView a tree v D same K)
  change read (variableMap B full K) v.val (pairCoord i j) = _
  exact left.trans (sameTree.trans (sameRow.trans (right.symm.trans view.symm)))

private theorem variableCount_eq (K : Fin D.mesh.count) :
    (B).variableCount K = a.variableCount (TreeRowNative.nativeCell l v.val D same K) := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh v.val = mesh at same
    subst mesh
    rfl

private theorem nativeVariable_inverse (K : Fin D.mesh.count) (i : Fin ((B).variableCount K)) :
    TreeRowNative.datumEquiv l v.val D same K (((B).variableRow K).symm i) =
      (a.variableRow (TreeRowNative.nativeCell l v.val D same K)).symm
        (i.cast (variableCount_eq a tree v D same K)) := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh v.val = mesh at same
    subst mesh
    let e := TreeRowNative.datumEquiv l v.val _ rfl K
    change Fin (a.variableCount K) at i
    change e ((e.trans (a.variableRow K)).symm i) = (a.variableRow K).symm i
    exact (congrArg e (Equiv.symm_trans_apply e (a.variableRow K) i)).trans
      (e.apply_symm_apply ((a.variableRow K).symm i))

private theorem nativeDeleted_read (K : Fin D.mesh.count) (u : Coord [(B).variableCount K]) :
    read ((B).deleted K) v.val u =
      deletedCode a (TreeRowNative.nativeCell l v.val D same K)
        ((u 0).cast (variableCount_eq a tree v D same K)) := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh v.val = mesh at same
    subst mesh
    change read (tree.pipeMaps (Packed.intVector (deletedCode a K))) v.val u = deletedCode a K (u 0)
    rw [read_pipeMaps]
    exact congrFun (Packed.intVector_read (deletedCode a K) (read tree v.val)) u

set_option maxHeartbeats 125000 in
private theorem nativeDeleted (K : Fin D.mesh.count) :
    read ((B).deleted K) v.val =
      TreeGauge.deletedFlags (C).gauge (kernelLayout B v.val) addresses K := by
  funext u
  refine (nativeDeleted_read a tree v D same K u).trans ?_
  let K' := TreeRowNative.nativeCell l v.val D same K
  let i := u 0
  let b := ((B).variableRow K).symm i
  let e := TreeRowNative.datumEquiv l v.val D same K
  let d := (a.variableRow K').symm (i.cast (variableCount_eq a tree v D same K))
  change (if ∃ c, p.gauge.labels c = d.1.1 ∧ p.gauge.deleted c = a.address K' d then 1 else 0) =
    (if ∃ c, p.gauge.labels c = b.1.1 ∧ p.gauge.deleted c = a.address K' (e b) then 1 else 0)
  have row : e b = d := nativeVariable_inverse a tree v D same K i
  have label : (e b).1.1 = b.1.1 := TreeRowNative.datum_label l v.val D same K b
  rw [← row, label]

private theorem nativePartViews :
    (B).imag = tree.pipeMaps (Packed.intVector (fun i => if p.evalImag i then 1 else 0)) ∧
    (B).slavedDirection = Queries.complexDirection slave tree p.gauge p.ends ∧
    (B).conjugateDirection =
      gatherOn tree (Queries.complexDirection slave tree p.gauge p.ends) id p.gauge.conjugate := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh v.val = mesh at same
    subst mesh
    exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 240000 in
private theorem nativePartMap : partMap overlay = partMap B := by
  obtain ⟨imag, slaved, conjugate⟩ := nativePartViews a tree v D same
  unfold partMap
  simp only [withDirectionQueries, conjugateMap, imag, slaved, conjugate,
    a.asPaper_tree tree v D same]; rfl

local notation "raw" => Packed.tables S C (read tree v.val)

private abbrev installedTables : KernelTables (T₀) (S).rows (B).variableCount p.slaved :=
  TreeGauge.kernelTables (C).gauge (kernelLayout B v.val) addresses
    (fun K => read ((B).cell K) v.val) (fun K => read ((B).rowVec K) v.val)

local notation "table" => installedTables a tree v D same

private abbrev installedRows (rows : TreeRowConditions.RowLayout S raw) :
    ∀ K, CellVariable R₀ K → Fin p.slaved → ℂ :=
  fun K b j => (TreeRowConditions.decodeRows S raw rows).rowVec K b j

local notation "rowValues" => installedRows a tree v D same

set_option maxHeartbeats 250000 in
private theorem installedMatches (rows : TreeRowConditions.RowLayout S raw) :
    (table).Matches (kernelLayout B v.val)
      (rowValues rows) := by
  have gaugeMatch : TreeGauge.CodesMatch (T₀).gauge (C).gauge (keyVals).dictionary := by
    change TreeGauge.CodesMatch
      (TreeCandidate.decodeGauge (C).gauge (keyVals).dictionary (C).ends)
      (C).gauge (keyVals).dictionary
    exact TreeCandidate.decodeGauge_codesMatch (C).gauge (keyVals).dictionary (C).ends
  exact TreeGauge.kernelTables_matches (D := D₀) (R := R₀) (T := T₀)
    (rows := (S).rows) (variableRows := (B).variableCount) (slaved := p.slaved) (keys := p.keys)
    (C).gauge (kernelLayout B v.val) addresses (keyVals).dictionary gaugeMatch
    (a.dictionary_unique tree v D same) (paperAssessment a tree v D same)
    (fun K => read ((B).cell K) v.val) (fun K => read ((B).rowVec K) v.val)
    (rowValues rows)
    (form_link a tree v D same) (row_link a tree v D same rows)

set_option maxHeartbeats 250000 in
private theorem installedProjections (rows : TreeRowConditions.RowLayout S raw) :
    TreeCandidateGaugeProgram.Projections B v.val table := by
  have sides : DirectionLinks overlay v.val table :=
    direction_links (D := D₀) (R := R₀) (s := S) (c := C) B full slave addresses v.val
      (a.dictionary_unique tree v D same) (nativeFull a tree v D same)
      (nativeSlaved a tree v D same) table
      (rowValues rows)
      (installedMatches a tree v D same rows)
  exact
    { cell := fun _ => rfl
      direction := fun K => (congrArg (fun m => read m v.val)
        (nativeCellDirection a tree v D same K).symm).trans (sides.cell K)
      credit := fun j => (congrArg (fun m => read m v.val)
        (nativeCreditDirection a tree v D same j).symm).trans (sides.credit j)
      rowVec := fun _ => rfl
      variableDir := fun K => (nativeVariableDirection a tree v D same K).symm.trans (sides.variableDir K)
      deleted := nativeDeleted a tree v D same
      part := (congrArg (fun m => read m v.val)
        (nativePartMap a tree v D same).symm).trans sides.part
      incidence := a.incidence_links tree v D same
      cover := a.cover_links tree v D same
      geometry := a.geometry_links v.val D same tree }

set_option maxHeartbeats 175000 in
/-- Replay the finite gauge program, including endpoint moments and row
transport, on the same packed embedding used by the row decoder. -/
theorem NativeLayout.gauge_of_witness (rows : TreeRowConditions.RowLayout S raw) :
    let T := TreeCandidate.decode S raw
    T.GaugeKeyConditions ∧ T.RealKeyConditions ∧ T.GaugeRowTransport (rowValues rows) := by
  let pass := subWitness (a.geometryWitness tree v) (qs := (a.views tree).regions)
    (fun _ hr => List.mem_append_left _ hr)
  let passing : (TreeCandidateGaugeProgram.certificate B).witness := ⟨v.val, by
    rw [a.paper_certificate v.val D same tree]
    exact pass.property⟩
  let clauses (t : Values P p.Data) : Prop :=
    let T := Packed.entry S C (read t v.val)
    T.GaugeKeyConditions ∧ T.RealKeyConditions ∧ T.GaugeRowTransport (rowValues rows)
  have gauge : clauses (B).tree := TreeCandidateGaugeProgram.keyConditions_of_witness
    B passing table (installedProjections a tree v D same rows) (rowValues rows)
    (installedMatches a tree v D same rows)
  exact (congrArg clauses (a.asPaper_tree tree v D same)).mp gauge

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
