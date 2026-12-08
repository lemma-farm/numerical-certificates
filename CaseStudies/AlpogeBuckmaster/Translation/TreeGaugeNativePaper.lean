import Translation.TreeGaugeNativeLayout
import Translation.TreeGaugeNativePressure
import Translation.TreeRowNative
import Translation.TreeCandidateProgramSubset
import Translation.TreeCandidateNativeDatum

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates (SkeletonKey keyOf)
open TreeCandidate TreeCandidate.Static TreeCandidate.Program
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeGauge (SkeletonRow PressureRow rowKey pressureZero)
open private pressureCode paperCode from Translation.TreeGaugeNativePressureData
open private pressureCode_eq flags_eq from Translation.TreeGaugeNativePressure
open private pressureDatum sourceMode TreeGaugePhysical.codeOK TreeGaugePhysical.modeOK from Translation.TreeGaugeNativeLayout
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
  {p : Static.Plan l} {q : KeyTable P shift p.keys} (a : NativeLayout p q)
  (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)

abbrev NativeLayout.views (tree : Values P p.Data) :=
  a.viewsUsing (datumKeyColumn l) tree

abbrev NativeLayout.regions (tree : Values P p.Data) :=
  a.regionsUsing (datumKeyColumn l) tree

abbrev NativeLayout.certificate (tree : Values P p.Data) := Program.certificate (a.regions tree)

def skeletonEquiv :
    SkeletonRow (l.decodeWithPins w D same) ≃ Σ K, NativeVar shift K :=
  paperNativeEquiv l w D same

set_option maxHeartbeats 750000 in
private theorem paperDatum_roundTrip (x : SkeletonRow (l.decodeWithPins w D same)) :
    let t := skeletonEquiv (l := l) w D same x
    paperDatum l w D same t.1 t.2 = x := by
  intro t
  exact (paperNativeEquiv_symm_apply l w D same t).symm.trans
    ((paperNativeEquiv l w D same).symm_apply_apply x)

set_option maxHeartbeats 750000 in
private theorem pressureDatum_eq (x : SkeletonRow (l.decodeWithPins w D same)) :
    pressureDatum (P := P) (skeletonEquiv (l := l) w D same x) =
      pressureZero (rowKey (l.decodeWithPins w D same) x) := by
  rcases x with ⟨K,v⟩
  let t := skeletonEquiv (l := l) w D same ⟨K,v⟩
  change ((pressureCode (KeySource.datum (P := P) t.1 t.2)).map
    fun b => decide (b.1 = 0)).getD false = _
  rw [pressureCode_eq l w D same]
  change ((paperCode (rowKey (l.decodeWithPins w D same) (paperDatum l w D same t.1 t.2))).map
    fun b => decide (b.1 = 0)).getD false = _
  rw [paperDatum_roundTrip w D same ⟨K,v⟩]
  cases rowKey (l.decodeWithPins w D same) ⟨K,v⟩ <;> rfl

private def pressureEquiv :
    PressureRow (l.decodeWithPins w D same) ≃
      {a : Σ K, NativeVar shift K // pressureDatum (P := P) a = true} :=
  (skeletonEquiv (l := l) w D same).subtypeEquiv (fun x => by
    rw [pressureDatum_eq w D same x])

set_option maxHeartbeats 800000 in
/-- Use the same native finite gauge views at the actual paper row types. -/
def NativeLayout.asPaper (tree : Values P p.Data) :
    let keys := q.values l w p D same
    TreeCandidateGaugeProgram.Layout P (p.realize w D same keys) (p.codes w D same keys) := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    intro keys
    let v := a.views tree
    exact
      { tree := tree
        variableCount := a.variableCount
        variableRow := fun K => (TreeRowNative.datumEquiv l w _ rfl K).trans (a.variableRow K)
        pressureRows := a.pressureRows
        pressureRow := (pressureEquiv (l := l) w _ rfl).trans a.pressureRow
        skeletonRows := a.skeletonRows
        skeletonRow := (skeletonEquiv (l := l) w _ rfl).trans a.skeletonRow
        cell := v.cell
        direction := v.direction
        credit := v.credit
        rowVec := v.rowVec
        variableDirection := v.variableDirection
        deleted := v.deleted
        imag := v.imag
        slavedDirection := v.slavedDirection
        conjugateDirection := v.conjugateDirection
        incidenceDirection := v.incidenceDirection
        incidenceWeight := v.incidenceWeight
        incidence := v.incidence
        coverDirection := v.coverDirection
        coverMoment := v.coverMoment
        geometryStrict := v.geometryStrict
        geometryCoordinate := v.geometryCoordinate }

private theorem sourceMode_eq (src : KeySource P shift) :
    sourceMode src = GaugeKey.keyMode (src.read l w D same) := by
  cases src with
  | datum K a =>
    change sourceMode (.datum K a) =
      GaugeKey.keyMode (rowKey (l.decodeWithPins w D same) (paperDatum l w D same K a))
    rw [paperDatum_rowKey]
    rcases a with ⟨ι,a⟩
    rcases a with a | a | a | a | a | a | a | a <;> rfl
  | velocity | gradient | pressure | corner | stream | privateKey => rfl

open private TreeCandidateGaugeProgram.codeOK TreeCandidateGaugeProgram.modeOK from Translation.TreeCandidateGaugeProgram

set_option maxHeartbeats 750000 in
private theorem code_eq :
    let keys := q.values l w p D same
    TreeCandidateGaugeProgram.codeOK (p.realize w D same keys) (p.codes w D same keys) =
      TreeGaugePhysical.codeOK (p := p) (q := q) := by
  intro keys
  change TreeGauge.codesPass p.gauge (pressureZero ∘ keys.dictionary) =
    TreeGauge.codesPass p.gauge (fun i => active q (0,some i))
  congr 1
  funext i
  exact (flags_eq (q := q) l w D same (0,some i)).1.symm

set_option maxHeartbeats 1300000 in
private theorem mode_eq :
    let keys := q.values l w p D same
    TreeCandidateGaugeProgram.modeOK (p.realize w D same keys) =
      TreeGaugePhysical.modeOK (p := p) (q := q) := by
  intro keys
  let S := p.realize w D same keys
  have active (i : Fin p.slaved) :
      (S.evalCell i).isNone = (p.evalCell i).isNone := by
    have decoded : S.evalCell i = (p.evalCell i).map (fun a => paperDatum l w D same a.1 a.2) := by
      cases D with
      | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
          pinValues actuatorValues coercivity formCoercivity pinWeight =>
        dsimp at same
        subst mesh
        rfl
    rw [decoded, Option.isNone_map]
  let key (i : Fin p.slaved) := (p.slavedKey i).map (fun a => (a.1, keys.dictionary a.2))
  change TreeGauge.modesPass
    (fun i => (S.evalCell i).isNone && (p.evalKappa i).isNone && (key i).isSome)
    (fun i => ((key i).map fun a => a.1.1).getD 0)
    (fun i => (key i).bind fun a => GaugeKey.keyMode a.2) = _
  unfold TreeGaugePhysical.modeOK
  congr 1
  · funext i
    rw [active i]
    simp only [key, Option.isSome_map]
  · funext i
    simp only [key, Option.map_map]
    rfl
  · funext i
    cases h : p.slavedKey i with
    | none => simp only [key, h, Option.map_none, Option.bind_none]
    | some a =>
      simp only [key, h, Option.map_some, Option.bind_some]
      exact (sourceMode_eq w D same (q.dictionary a.2)).symm

set_option maxHeartbeats 1000000 in
theorem NativeLayout.paper_certificate (tree : Values P p.Data) :
    TreeCandidateGaugeProgram.certificate (a.asPaper w D same tree) = (a.views tree).certificate := by
  rw [← (a.asPaper w D same tree).static_certificate]
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    let D₀ : CellLayerData k C e m :=
      ⟨cert, pieces, bounds, given, givenHess, givenLabels, azimuthOrder, l.toLayout.mesh w,
        rows, model, modelErrors, charges, pinValues, actuatorValues, coercivity, formCoercivity, pinWeight⟩
    let keys := q.values l w p D₀ rfl
    let S := p.realize w D₀ rfl keys
    let v := a.views tree
    let v' : TreeCandidateGaugeProgram.StaticViews P n p.width p.slaved p.gaugeClasses
        l.patchCount a.pressureRows a.skeletonRows l.rowCount a.variableCount
        (fun j => (l.patch j).dataCount) := { v with
      codeValid := TreeCandidateGaugeProgram.codeOK S (p.codes w D₀ rfl keys)
      modeValid := TreeCandidateGaugeProgram.modeOK S }
    have hc : TreeCandidateGaugeProgram.codeOK S (p.codes w D₀ rfl keys) =
        TreeGaugePhysical.codeOK (p := p) (q := q) := code_eq w D₀ rfl
    have hm : TreeCandidateGaugeProgram.modeOK S =
        TreeGaugePhysical.modeOK (p := p) (q := q) := mode_eq w D₀ rfl
    have eq : (a.asPaper w D₀ rfl tree).staticViews = a.views tree := by
      change v' = v
      dsimp only [v']
      rw [hc, hm]
      rfl
    exact congrArg TreeCandidateGaugeProgram.StaticViews.certificate eq

def NativeLayout.gaugeWitness (tree : Values P p.Data) (v : (a.certificate tree).witness)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh v.val = D.mesh) :
    (TreeCandidateGaugeProgram.certificate (a.asPaper v.val D same tree)).witness := by
  let sub := subWitness v (qs := (a.views tree).regions)
    (fun _ hr => List.mem_append_left _ hr)
  refine ⟨v.val, ?_⟩
  rw [a.paper_certificate v.val D same tree]
  exact sub.property

theorem NativeLayout.pressure_pass (tree : Values P p.Data) (v : (a.certificate tree).witness)
    (r : Region P (Tests p.width)) (mem : r ∈ a.basis.regions l) (ε : ℝ) (positive : 0 < ε) :
    r.Mem v.val (tests (fun _ => 0) ε) :=
  witness_mem _ v _ (List.mem_append_right _ mem) _ _ positive

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
