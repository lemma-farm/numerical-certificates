import Translation.TreeGaugeNativeDictionary
import Translation.TreeGaugeDirectionLinks
import Translation.TreeRowNativeRead
import Translation.TreeRowNativeUnused
import Translation.TreeRowNativeEmbedding
import Translation.TreeCandidateStatic
import Translation.TreeGaugeNativeGeometry

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open TreeCandidate TreeCandidate.Static TreeCandidate.Program
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidateGaugeProgram (treeAt kernelLayout)
open TreeGauge (KernelTables CellVariable)
open private cellAddress from Translation.TreeGaugeDirections
open private datumAddress fullAddress slavedAddress fullQueries slavedQueries from Translation.TreeGaugeNativeLayout
open private identityView from Translation.TreeGaugeNativeDictionarySchedule
open private TreeRowNative.cellForm_paper from Translation.TreeRowNativeUnused
open private datumAddress_links from Translation.TreeGaugeNativeDictionary
open private paperDatum_label from Translation.TreeGaugeNativeGeometry
open private TreeRowNative.Plan.port_address TreeRowNative.Plan.extra_address from Translation.TreeRowNativeEmbedding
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
local notation "keys" => q.values l v.val p D same
local notation "S" => p.realize v.val D same keys
local notation "C" => p.codes v.val D same keys

set_option maxHeartbeats 300000 in
private theorem fullAddress_links (K : Fin D.mesh.count) (b : SignedTree.CellRow R₀ K) :
    let a' := (fullAddress a) ((S).embeddingRow ⟨K,b⟩)
    a'.1 = (cellAddress (D := D₀) (R := R₀) K b).1 ∧ addressKey (keys).dictionary a' = (cellAddress (D := D₀) (R := R₀) K b).2 := by
  rcases b with (b | j) | i
  · change let addr := (fullAddress a) (l.paperEmbedding v.val D same ⟨K,.inl (.inl b)⟩)
      addr.1 = _ ∧ addressKey (keys).dictionary addr = _
    rw [TreeRowNative.datum_embedding]
    simpa only [fullAddress, Equiv.symm_apply_apply] using datumAddress_links a tree v D same K b
  · rw [TreeRowNative.Plan.port_address (p := p) v.val D same keys K j]
    simp only [fullAddress, Equiv.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  · rw [TreeRowNative.Plan.extra_address (p := p) v.val D same keys K i]
    simp only [fullAddress, Equiv.symm_apply_apply]
    exact ⟨rfl,rfl⟩

set_option maxHeartbeats 350000 in
private theorem slavedAddress_links (i : Fin p.slaved) :
    let a' := (slavedAddress a) i
    a'.1 = (slavedKeyAddress T₀ i).1 ∧ addressKey (keys).dictionary a' = (slavedKeyAddress T₀ i).2 := by
  have decoded : (T₀).evalCell i =
      (p.evalCell i).map (fun x => paperDatum l v.val D same x.1 x.2) := by
    change (S).evalCell i = _
    cases D with
    | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
        pinValues actuatorValues coercivity formCoercivity pinWeight =>
      change l.toLayout.mesh v.val = mesh at same
      subst mesh
      rfl
  rcases h : p.evalCell i with none | ⟨K,b⟩
  · have kappa : (T₀).evalKappa i = p.evalKappa i := rfl
    have key : (T₀).skelKey i = (p.slavedKey i).map (fun pr => (pr.1, (keys).dictionary pr.2)) := rfl
    simp only [slavedAddress, h, slavedKeyAddress, decoded, Option.map_none, kappa, key]
    cases p.evalKappa i <;> cases p.slavedKey i <;> exact ⟨rfl,rfl⟩
  · simp only [slavedAddress, h, slavedKeyAddress, decoded, Option.map_some, cellAddress]
    exact ⟨(paperDatum_label a tree v D same K b).symm, a.dictionary_key tree v D same K b⟩

set_option maxHeartbeats 170000 in
private theorem nativeFull :
    FullDirections (D := D₀) (R := R₀) (s := S) (c := C)
      B (fullQueries a (datumKeyColumn l) tree) v.val := by
  have data : (fullQueries a (datumKeyColumn l) tree).Matches v.val (keys).dictionary :=
    a.basis.queries_match l tree (fullAddress a) v.val D same
      (a.pressure_pass tree (a.geometryWitness tree v))
  refine ⟨data, ?_, ?_⟩
  · intro K b
    exact (fullAddress_links a tree v D same K b).1
  · intro K b
    exact (fullAddress_links a tree v D same K b).2

set_option maxHeartbeats 170000 in
private theorem nativeSlaved :
    SlavedDirections (D := D₀) (R := R₀) (s := S) (c := C)
      B (slavedQueries a (datumKeyColumn l) tree) v.val := by
  have data : (slavedQueries a (datumKeyColumn l) tree).Matches v.val (keys).dictionary :=
    a.basis.queries_match l tree (slavedAddress a) v.val D same
      (a.pressure_pass tree (a.geometryWitness tree v))
  refine ⟨data, ?_, ?_⟩
  · intro i
    exact (slavedAddress_links a tree v D same i).1
  · intro i
    exact (slavedAddress_links a tree v D same i).2

private def paperAddress (K : Fin D.mesh.count) (i : Fin ((B).variableCount K)) : Fin p.keys :=
  let K' := TreeRowNative.nativeCell l v.val D same K
  a.address K' (TreeRowNative.datumEquiv l v.val D same K (((B).variableRow K).symm i))

private theorem paperAssessment (K : Fin D.mesh.count) (d : CellVariable R₀ K) :
    (keys).dictionary (paperAddress a tree v D same K ((B).variableRow K d)) =
      TreeGauge.rowKey R₀ ⟨K,d⟩ := by
  let lookup (x : CellVariable R₀ K) :=
    (keys).dictionary (a.address (TreeRowNative.nativeCell l v.val D same K)
      (TreeRowNative.datumEquiv l v.val D same K x))
  have eq := ((B).variableRow K).symm_apply_apply d
  exact (congrArg lookup eq).trans (datumAddress_links a tree v D same K d).2

private theorem cellView (K : Fin D.mesh.count) :
    (B).cell K = l.cellForm (TreeRowNative.nativeCell l v.val D same K) := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh v.val = mesh at same
    subst mesh
    rfl

set_option maxHeartbeats 400000 in
private theorem form_link (K : Fin D.mesh.count) (b d : SignedTree.CellRow R₀ K) :
    read ((B).cell K) v.val (pairCoord ((S).cellRow K b) ((S).cellRow K d)) = (R₀).cellForm K b d := by
  rw [cellView a tree v D same K]
  have h := TreeRowNative.cellForm_paper p identityView tree v.val D same keys K b d
  rw [read_pipeMaps] at h
  exact h

local notation "raw" => Packed.tables S C (read tree v.val)

private theorem row_link (rows : TreeRowConditions.RowLayout S raw)
    (K : Fin D.mesh.count) (b : CellVariable R₀ K) (j : Fin p.slaved) :
    read ((B).rowVec K) v.val (pairCoord ((B).variableRow K b) j) =
      (TreeRowConditions.decodeRows S raw rows).rowVec K b j := by
  have exactRow := TreeRowNative.packedRow_paper l v.val D same p tree v.val keys rows K b j
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh layerRows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    let e := TreeRowNative.datumEquiv l v.val _ rfl K
    let ix := (a.variableRow K) (e b)
    change read (TreeRowNative.packedRows p tree K (a.variableRow K).symm) v.val (pairCoord ix j) = _
    rw [TreeRowNative.packedRows_at]
    have hx : (a.variableRow K).symm ix = e b := (a.variableRow K).symm_apply_apply (e b)
    rw [hx]
    have h := TreeRowNative.packedRow_at p tree v.val K (e b) j
    exact h.symm.trans exactRow

theorem NativeLayout.asPaper_tree : (B).tree = tree := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh v.val = mesh at same
    subst mesh
    rfl

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
