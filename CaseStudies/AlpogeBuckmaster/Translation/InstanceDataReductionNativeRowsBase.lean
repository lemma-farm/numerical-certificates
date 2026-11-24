import Translation.InstanceDataReductionNativeRowsBaseSchedule
import Translation.InstanceDataReductionNativeRowsGlobal
import Translation.TreeGaugeNativeKernel
import Translation.TreeRowNativeEmbedding
import Translation.TreeRowHeadGauge
import Translation.NativeRowConditionsGiven

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown.CertCell CellCalculus TreeCandidate.Program
noncomputable section

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
  (g : TreeGaugePhysical.NativeLayout v.tree v.keys)

set_option maxHeartbeats 350000 in
private theorem InputLayout.gaugeConditions_at
    (test : (g.withDictionary v.treeInput).witness) :
    let w := test.val
    let p := v.treeLayout s a w
    let d := v.treeTables s a w
    let r := v.rowsLayout s a w
    TreeRowConditions.DecodedGaugeChecks p d r := by
  exact g.gauge_of_witness v.treeInput test (v.layerSource s a test.val)
    (v.sameMesh s a test.val) (v.rowsLayout s a test.val)

private theorem decodedHeadChecks
    {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (p : TreeCandidate.Layout R) (d : TreeCandidate.Tables p) (r : TreeRowConditions.RowLayout p d)
    (gauge : TreeRowConditions.DecodedGaugeChecks p d r)
    (nonzero : D.azimuthOrder ≠ 0) (cell : CellCalculusConditions D R) :
    TreeRowConditions.HeadChecks p :=
  TreeRowConditions.headChecks_of_gauge (s := p) (T := TreeCandidate.decode p d)
    gauge.1 nonzero cell.layouts_valid

set_option allowUnsafeReducibility true in
attribute [local irreducible] TreeRowConditions.GlobalPasses

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2000 in
theorem InputLayout.baseRow_of_witness
    (test : (v.baseRowCertificate s a g).witness)
    (order : (v.inputs s a test.val).D.azimuthOrder = (rowLayout s).rowShift.rows.azimuthOrder)
    (positiveOrder : (v.inputs s a test.val).D.azimuthOrder ≠ 0)
    (cell : CellCalculusConditions
      ((cellLayout s a).withCharges test.val (v.layerSource s a test.val) (v.sameMesh s a test.val))
      ((cellLayout s a).decodeWithPins test.val (v.layerSource s a test.val) (v.sameMesh s a test.val))) :
    let w := test.val
    let I := v.inputs s a w
    let p := v.treeLayout s a w
    let d := v.treeTables s a w
    let r := v.rowsLayout s a w
    TreeRowConditions.Checks p d r I.N.globalError ∧ TreeRowConditions.DecodedGaugeChecks p d r := by
  intro w I p d r
  trace "BASE entered"
  let gw := v.baseGaugePass s a g test
  have gwVal : gw.val = w := rfl
  trace "BASE gauge payload"
  let clauses (x : Tensor P) : Prop :=
    TreeRowConditions.DecodedGaugeChecks (v.treeLayout s a x) (v.treeTables s a x) (v.rowsLayout s a x)
  have atGauge : clauses gw.val := v.gaugeConditions_at s a g gw
  trace "BASE gauge replay"
  have gauge : clauses w := (congrArg clauses gwVal).mp atGauge
  trace "BASE gauge transported"
  let gl : (v.rowPlan.globalCertificate v.treeInput (v.globalScalars s a)).witness :=
    subWitness (rs := v.baseRowRegions s a g)
    (qs := v.rowPlan.globalRegions v.treeInput (v.globalScalars s a)) test
    (fun _ hr => List.mem_append_left _ (List.mem_append_right _ hr))
  trace "BASE global subwitness"
  let region := v.rowPlan.embeddingRegion v.treeInput
  have member : region ∈ v.baseRowRegions s a g :=
    List.mem_append_right _ List.mem_cons_self
  trace "BASE embedding member"
  have embed := v.rowPlan.embedding_of_mem w (v.layerSource s a w) (v.sameMesh s a w) (v.keyValues s a w)
    v.treeInput w v.rowSources (fun ε hε =>
      witness_mem (v.baseRowRegions s a g) test region member (fun _ => 0) ε hε)
  trace "BASE embedding replay"
  let Q := (cellLayout s a).withCharges w (v.layerSource s a w) (v.sameMesh s a w)
  let R := (cellLayout s a).decodeWithPins w (v.layerSource s a w) (v.sameMesh s a w)
  have nonzero : Q.azimuthOrder ≠ 0 := positiveOrder
  trace "BASE order"
  have head := decodedHeadChecks (D := Q) (R := R) p d r gauge nonzero cell
  trace "BASE head"
  have keyOrder : p.keyLayout.order = Q.azimuthOrder :=
    (v.keys.order (cellLayout s a) w).trans order.symm
  trace "BASE key order"
  let globals (x : Tensor P) : Prop :=
    let J := v.inputs s a x
    let p := v.treeLayout s a x
    let d := v.treeTables s a x
    let r := v.rowsLayout s a x
    TreeRowConditions.GlobalPasses d.global
      (fun i => finSumFinEquiv (.inl (v.rowPlan.kappa i)))
      (fun i => finSumFinEquiv (.inr (v.rowPlan.zeta i)))
      J.D.coercivity J.D.cert.multiplierWeight J.D.pinWeight J.N.globalError ∧
    TreeGauge.EntriesVanish (fun o => (d.freeMap o : ℂ)) ∧
    ∀ i : Fin (Reduction.parameters s),
      (p.evalCell (r.kappa i)).isNone = true ∧ p.evalKappa (r.kappa i) = some i
  have checkedGlobals : globals gl.val :=
    ⟨v.global_of_witness s a gl, v.freeMap_of_witness s a gl, v.kappa_of_witness s a gl⟩
  trace "BASE globals replay"
  have glVal : gl.val = w := rfl
  have onInput : globals w := (congrArg globals glVal).mp checkedGlobals
  trace "BASE globals transported"
  obtain ⟨globalPass, freePass, kappaPass⟩ := onInput
  trace "BASE globals destructured"
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · trace "BASE field embed"
      exact embed
    · trace "BASE field order"
      exact keyOrder
    · trace "BASE field head"
      exact head
    · trace "BASE field global"
      have kappa : r.kappa = v.rowPlan.kappa := rfl
      have zeta : r.zeta = v.rowPlan.zeta := rfl
      have coercivity : I.D.coercivity = Q.coercivity := rfl
      have weight : I.D.cert.multiplierWeight = Q.cert.multiplierWeight := rfl
      have pinWeight : I.D.pinWeight = Q.pinWeight := rfl
      change TreeRowConditions.GlobalPasses d.global
        (fun i => finSumFinEquiv (.inl (r.kappa i)))
        (fun i => finSumFinEquiv (.inr (r.zeta i)))
        Q.coercivity Q.cert.multiplierWeight Q.pinWeight I.N.globalError
      rw [kappa, zeta, ← coercivity, ← weight, ← pinWeight]
      change TreeRowConditions.GlobalPasses (v.treeTables s a w).global
        (fun i => finSumFinEquiv (.inl (v.rowPlan.kappa i)))
        (fun i => finSumFinEquiv (.inr (v.rowPlan.zeta i)))
        (v.inputs s a w).D.coercivity (v.inputs s a w).D.cert.multiplierWeight
        (v.inputs s a w).D.pinWeight (v.inputs s a w).N.globalError
      trace "BASE global target exact"
      trace_state
      exact globalPass
    · trace "BASE field free"
      exact freePass
    · trace "BASE field kappa"
      exact kappaPass
  · trace "BASE field gauge"
    exact gauge

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
