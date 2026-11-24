import Translation.CellReductionInstalledModelAgreement
import Translation.CellReductionConditions
import Translation.CellCalculusRecordPrior
import Translation.CellModelSplitReductionBase
import Translation.InstanceDataReductionPeriod

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CertCell.GivenShape Breakdown.CertCell.CellCalculus
open FourierReference CellCalculusRecord
open private box_at from Translation.CellReductionConditions
noncomputable section

/-- Geometry, parameter, entry, charge and period facts for the installed cell calculus. -/
structure InstalledFacts (l : FiniteLayout P S k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) where
  order : D.azimuthOrder = S.rows.azimuthOrder
  geometry : CellCalculusLayout.Geometry S (l.toLayout.rowData w)
  params : CellCalculusLayout.ParamReplay S (l.toLayout.rowData w) (l.toLayout.plan w) w
  entries : EntryChecks l w D same
  charge : ResolvedCharges (l.withCharges w D same)
  period : ∀ K, IsPeriodModel D.cert.params D.cert.period D.model.periodInverse (D.modelErrors K).periodInverse

private theorem leaf_of_resolvedRows {P : TensorTy} {n k : ℕ} {S : RowShift.Layout n}
    (L : FiniteLayout P S k) (rows : ResolvedCoefficientRows P S)
    (ch : ChargeFields P) (basis : BasisFields P n) (w : Tensor P)
    (passed : (recordPrograms L (parameterDomain P k) (resolvedCoefficientFields rows) ch basis).Checked w)
    (D : CellLayerData k C e m) (mesh : L.toLayout.mesh w = D.mesh)
    {cover : ModeCoverLabels.Layout e m} (A : CoefficientEnclosure.CoverData D cover) (cls : cover.Bucket → C)
    (lower : CoefficientConditions D ((coverWithResolvedRows L rows w D mesh A).decode cls)) :
    let Q := L.withCharges w D mesh
    ∀ K, ∀ q ∈ Q.cert.params, CellLeaf.Checks L.leaf w (K.cast (congrArg CellMesh.count mesh).symm)
      (Q.mesh.box K) (fun i p => ModeCoefficients.ofPieces (Q.pieces q) (Q.cert.period q)
        (Q.bounds q) Q.cert.weightFn Q.azimuthOrder i p) (Q.charges (some K)) := by
  intro Q K q hq
  change Fin D.mesh.count at K
  change q ∈ D.cert.params at hq
  have leaf := recordLeafChecks_of_resolvedRows L (parameterDomain P k) rows ch basis w
    passed D mesh A cls lower q hq trivial K
  let i : Fin n := K.cast (congrArg CellMesh.count mesh).symm
  have atBox : (L.toLayout.mesh w).box i = D.mesh.box K := box_at mesh K
  dsimp only at leaf
  change CellLeaf.Checks L.leaf w i ((L.toLayout.mesh w).box i) _
    ((L.charges w).modeCharges i ((L.toLayout.mesh w).box i)) at leaf
  change CellLeaf.Checks L.leaf w i (D.mesh.box K) _
    ((L.charges w).modeCharges i (D.mesh.box K))
  rwa [atBox] at leaf

private theorem entries_of_resolvedRows {P : TensorTy} {n k : ℕ} {S : RowShift.Layout n}
    (L : FiniteLayout P S k) (rows : ResolvedCoefficientRows P S)
    (ch : ChargeFields P) (basis : BasisFields P n) (w : Tensor P)
    (passed : (recordPrograms L (parameterDomain P k) (resolvedCoefficientFields rows) ch basis).Checked w)
    (D : CellLayerData k C e m) (mesh : L.toLayout.mesh w = D.mesh)
    {cover : ModeCoverLabels.Layout e m} (A : CoefficientEnclosure.CoverData D cover) (cls : cover.Bucket → C)
    (lower : CoefficientConditions D ((coverWithResolvedRows L rows w D mesh A).decode cls))
    (errors : ∀ i, (L.modelErrors i).eval (.cons w .nil) =
      .cons (CellBoxReplay.errorVector (D.modelErrors (i.cast (congrArg CellMesh.count mesh)))) .nil)
    (facts : InstanceModel.ModelFacts D)
    (signs : ∀ K, CellModelSplit.ErrorSigns (D.modelErrors K))
    (model : CellModelSplit.Checks D) : EntryChecks L w D mesh :=
  ⟨leaf_of_resolvedRows L rows ch basis w passed D mesh A cls lower, passed.box, errors,
    ⟨facts.conjugate_closed, facts.velocity_off_labels, facts.vorticity_off_labels,
      facts.strain_off_labels, facts.vorticityGrad_off_labels⟩, signs,
    ⟨model.velocity, model.vorticity, model.strain, model.vortGradient⟩⟩

variable {n width c e m extra : ℕ} {s : InstanceData.Reduction.Layout n width c e m}
local notation "P" => Data s extra
local notation "k" => InstanceData.Reduction.parameters s
local notation "S" => RowActuators.Layout.rowShift (InstanceData.Reduction.rowLayout s)
variable {l : Record s extra}
variable {rows : ResolvedCoefficientRows (Data s extra) (InstanceData.Reduction.rowLayout s).rowShift}
variable {basis : BasisFields (Data s extra) n}
variable {pivots : ParameterSlices (installedRecord s extra l).toLayout}

attribute [local irreducible] completeCellCertificate withParameters Model.certificate
  InstanceData.Reduction.certificate

set_option maxRecDepth 2400 in
set_option maxHeartbeats 2000000 in
def installedFacts_of_witness (w : (completeCellCertificate (s := s) (extra := extra) l rows basis pivots).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData k (Fin c) e m) (count : D.mesh.count = n) (B : ReductionEntries k)
    (degrees : CellCalculusLayout.positiveDegrees S)
    (linked : ∀ K ι, ((pivots.values K ι).eval (.cons w.val .nil)).get .here =
      CellParam.Selection.blockTensor (((installedRecord s extra l).toLayout.plan w.val).selection K ι))
    {cover : ModeCoverLabels.Layout e m}
    (A : CoefficientEnclosure.CoverData (installedData s extra w.val reps D count B) cover) (cls : cover.Bucket → Fin c)
    (lower : CoefficientConditions (installedData s extra w.val reps D count B)
      ((coverWithResolvedRows (installedRecord s extra l) rows w.val (installedData s extra w.val reps D count B)
        (installedMesh s extra l w.val reps D count B) A).decode cls))
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (regular : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
      DifferentiableKeys (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (fourier : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
      let A := ProfileField.shapeParams c rs v.val
      let F := (ProfileField.givenJets c rs v.val).model
      ConjugateKeys A F ∧ FlipKeys A F ∧ ExactModes A F ∧ HessianWaves A F) :
    InstalledFacts (installedRecord s extra l) w.val (installedData s extra w.val reps D count B) (installedMesh s extra l w.val reps D count B) := by
  let L := installedRecord s extra l
  let d := installedData s extra w.val reps D count B
  let mesh := installedMesh s extra l w.val reps D count B
  let cells := installedPrograms (s := s) (extra := extra) l rows basis
  let j : (withParameters s extra cells pivots).witness := installedWitness (s := s) (extra := extra) (l := l) (rows := rows) (basis := basis) (pivots := pivots) w
  let v := originalWitness (s := s) (extra := extra) (cells := cells) pivots j
  let r := reductionWitness (s := s) (extra := extra) (cells := cells) v
  let u := read (reductionInput s extra) w.val
  have ru : r.val = u := reductionWitness_val (s := s) (extra := extra) (cells := cells) v
  have passed := checked_of_witness (s := s) (extra := extra) (cells := cells) v
  have geometry : CellCalculusLayout.Geometry S (L.toLayout.rowData w.val) :=
    geometry_of_witness (s := s) (extra := extra) (cells := cells) v degrees
  have pivotChecks := parameters_of_witness (s := s) (extra := extra) (cells := cells) pivots j linked
  have piv := ParameterChecks.replay L.toLayout pivots w.val pivotChecks
  have rawSigns := CellModelSplit.reduction_error_signs s r reps D count B
  have period := InstanceData.Reduction.period_model s r reps D count B
  rw [ru] at rawSigns period
  have facts := InstanceData.Reduction.model_facts s u reps D count B
  let mv := modelWitness (s := s) (extra := extra) (l := l) (rows := rows) (basis := basis) (pivots := pivots) w
  have model := Model.checks_of_witness d (installedModelLayout s extra) mv
    (installedModel_agreement (s := s) (extra := extra) w.val r ru
      reps D count B agree regular (fun c rs v => ⟨(fourier c rs v).1, (fourier c rs v).2.1⟩))
  have charge := reductionChargeBound_of_witness s extra (installedCosts s extra l)
    (parameterDomain P k) (resolvedCoefficientFields rows) basis v reps D count B fourier
  have entries : EntryChecks L w.val d mesh :=
    entries_of_resolvedRows L rows (reductionChargeFields s extra) basis w.val passed d mesh A cls lower
      (installedErrorValues_eq s extra l w.val reps D count B) facts rawSigns model
  exact ⟨rfl, geometry, piv, entries, charge, period⟩

end
end AlpogeBuckmaster.Translation.CellReduction
