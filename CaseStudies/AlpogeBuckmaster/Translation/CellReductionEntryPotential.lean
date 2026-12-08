import Translation.CellReductionEntryPotentialSchedule
import Translation.CellReductionEntryInstalled
import Translation.CellReductionEntryBasis
import Translation.InstanceDataReductionNativeCompanionsRegions
import Translation.AssemblyPotentialNativeBudgetInstalled
import Translation.AssemblyPotentialNativeMomentDensityInstalled
import Translation.AssemblyPotentialNativeMomentPortField
import Translation.AssemblyPotentialNativeMomentReplay

namespace AlpogeBuckmaster.Translation.CellReduction

open NumericalCertificates Breakdown.CertCell
open InstanceData.Reduction (Layout rowLayout)
open InstanceData.Reduction.Native
open AssemblyPotential AssemblyPotential.ProfileProgram
noncomputable section

namespace CellLayout

set_option hygiene false

variable {n width c e m extra envelopeDegree : ℕ}

variable {s : Layout n width c e m} {record : Record s extra}
    {sources : Sources s (Data s extra)} (z : CellLayout s extra record sources)
    (l : EntryLayout s z.source z.input envelopeDegree)

local notation "a" => z.source
local notation "v" => z.input
local notation "L" => (a).cells.forReduction s (a).reduction
local notation "rows" => l.potentialRows z.radial z.height
local notation "p" => z.entryPrograms l rows

variable (parent : z.certificate.witness)

local notation "x" => parent.val
local notation "B" => entries s a (v).shells (v).offset x
local notation "D" => replayData s a x (v).reps B
local notation "same" => cellMesh s a x (v).reps B
local notation "I" => (v).inputs s a x
local notation "Rng" =>
  AssemblyGamma.nativeRangeFromPlan (v).tree (v).treeInput x D same ((v).keyValues s a x)
    (v).rowPlan (v).rowSources l.query

open CellCalculusRecord
open private reductionRowWitness_val from Translation.CellCalculusRecordReduction

attribute [local irreducible] Region.Mem in
set_option maxRecDepth 2800 in
set_option maxHeartbeats 1100000 in
private theorem entryCreditIncluded :
    IncludedAt x z.credit.certificate.premise z.credit.certificate.conclusion := by
  let credit := z.credit.creditWitness (identityView (Data s extra))
    (join (identityView (Data s extra)) (identityView (Data s extra)) z.installedPair
      (z.input.tree.certificate (identityView (Data s extra)) z.input.treeInput)) parent
  have sameTensor : credit.val = x := rfl
  unfold IncludedAt
  simpa only [sameTensor] using credit.property

set_option allowUnsafeReducibility true in
attribute [local irreducible] withCompanionChecks withNativeCoverChecks
  withFarFieldChecks withChargeChecks Assembly.CellVars AssemblyRows.WeakMargins
  tailUnweightedForm PotentialMomentLayout.views in
set_option maxRecDepth 3100 in
set_option maxHeartbeats 2400000 in
/-- Replay the potential conditions on the same native input tuple from the
fixed companion tests, the installed basis and the checked row range. -/
theorem entryPotentialChecked_of_pass
    (hessian : ∀ (chart : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate chart rs).witness),
        let P := ProfileField.shapeParams chart rs u.val
        let J := (ProfileField.givenJets chart rs u.val).model
        FourierReference.ConjugateKeys P J ∧ FourierReference.FlipKeys P J ∧
          FourierReference.ExactModes P J ∧ FourierReference.HessianWaves P J)
    (h : IncludedAt x (p).companions.premise (p).companions.conclusion)
    (mesh : IsCellMesh (I).D.mesh)
    (range : (Rng).Matches x) : EntryReplay (I).Y := by
  let ws : (p).companions.witness := ⟨x, h⟩
  let cover := coverOfCompanionChecks s a v l.farField (potentialCompanionRows s a rows) ws
  let far := beforeNativeCoverChecks s a v l.farField cover
  let charges := beforeFarFieldChecks s a l.farField far
  let reduction : (InstanceData.Reduction.certificate s).witness :=
    ⟨(a).data x, reductionPass_of_chargeWitness s a charges⟩
  let row := reductionRowWitness s reduction
  have rowAt : row.val = (L).toLayout.rowData x :=
    (reductionRowWitness_val s reduction).trans
      ((reductionRowView_eval s reduction.val).symm.trans ((a).cells.reductionRows s (a).reduction x).symm)
  have axis := fun K => AssemblyGamma.axis_at_native L x D same K row rowAt
  let w := otherOfCompanionChecks s a v l.farField (potentialCompanionRows s a rows) ws
  have checked (c : Σ ts, Certificate (Data s extra) ts) (hc : c ∈ rows) :
      IncludedAt x c.2.premise c.2.conclusion :=
    SharedRows.pass _ w c (List.mem_cons_of_mem _ hc)
  let o := nativeDensityOperands s a v z.radial z.height
  let density := nativeDensityCertificate s a v z.radial z.height l.moments
  let densityPass : density.witness := ⟨x, checked ⟨_,density⟩ (by
    unfold EntryLayout.potentialRows
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)))⟩
  have maps : o.Matches («a» := (v).assembly) x D same := by
    refine nativeDensityOperands_matches (P := Data s extra) s a v z.radial z.height x ?_
    intro K
    simpa only [InputLayout.layerSource, InputLayout.sameMesh] using z.entryNativeEnergyMatches parent K
  have densityChecks := nativeDensityChecks_of_pass s a v z.radial z.height x l.moments
    densityPass rfl reduction rfl axis maps
  have ports := portFields_of_pass o x D same maps l.moments
    (fun c hc => checked c (by
      unfold EntryLayout.potentialRows
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ hc)))))
  have source := sourceFields_of_pass o x D same maps
    (fun c hc => checked c (by
      unfold EntryLayout.potentialRows
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ hc)))))
  have rawMesh : IsCellMesh (D).mesh := by
    simpa only [InputLayout.inputs, withCharges_eq] using mesh
  have rangeChecker := l.moments.rangeChecks (v).rowPlan (v).treeInput x D same ((v).keyValues s a x)
    (v).rowSources l.query (fun c hc => checked c (by
      unfold EntryLayout.potentialRows
      exact List.mem_append_right _ (List.mem_append_left _ hc)))
    (AssemblyRows.cellActuatorModel ((L).withCharges x D same)) rawMesh axis range
  have withDensity := rangeChecker (fun K term i j => by
    simpa only [InputLayout.layerSource, InputLayout.sameMesh] using densityChecks K term i j)
  have moments := withDensity (fun K ι j d point inside => by
    simpa only [InputLayout.layerSource, InputLayout.sameMesh] using ports K ι j d point inside)
  have credit := entryCreditIncluded z parent
  have budgetReplay := (v).potentialBudgets_of_pass s a l.creditLabel x
    (fun c hc => checked c (by
      unfold EntryLayout.potentialRows
      exact List.mem_append_left _ hc))
    reduction rfl mesh z.credit.native credit
  have budgets := budgetReplay (by
    simp only [InputLayout.inputs, AssemblyCellBlocks.Packed.CoverViews.rawEntries]
    exact source)
  have region := (v).potentialRegion_of_pass s a x hessian reduction.property (potentialRegionPass_of_companionWitness s a v l.farField rows ws)
  have replay := (v).potential_of_pass s a x (chargePass_of_chargeWitness s a charges)
    rawMesh z.credit.native credit region (rangeWidth := (Rng).width)
  simp only [InputLayout.inputs, InputLayout.potentialAxes, AssemblyCellBlocks.Packed.CoverViews.rawEntries] at replay ⊢
  have replayColumns := replay (Rng).columns
  have replayViews := replayColumns (l.moments.views x D same)
  have replayBudgets := replayViews (potentialCreditLabels s a v l.creditLabel x) budgets
  exact replayBudgets moments

end CellLayout
end
end AlpogeBuckmaster.Translation.CellReduction
