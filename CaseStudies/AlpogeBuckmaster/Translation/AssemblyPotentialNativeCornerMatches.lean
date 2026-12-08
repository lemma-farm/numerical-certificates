import Translation.AssemblyPotentialNativeCornerReplay
import Translation.AssemblyPotentialNativeLocalMatches
import Translation.AssemblyEntryChecksNativeStaticCells

namespace AlpogeBuckmaster.Translation.AssemblyPotential.Packed

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open CellReductionCredit (ScalarMap scalarAt constant_eval)
open CellReductionPivot (entry_eval finiteSum_eval Arithmetic binary_eval)
open private bandWeight finiteMax creditChargeMap from Translation.AssemblyPotentialNativeCornerStatic
open private localCurl_at localGrad_at gradCostMap_at from Translation.AssemblyPotentialNativeLocalSound
open private pairMargin pairMargin_eval from Translation.AssemblyRowFunctionalNativeBudgetPacked
open private slackLabels from Translation.AssemblyPotentialNativeCornerStatic
open private bandDemand exteriorDemand creditCap from Translation.AssemblyPotentialNativeCornerBudgets
open private gradCost from Translation.AssemblyPotentialLocal
open private maximum_eval from Translation.AssemblyRowFunctionalNativeFaces
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 1000000

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges

private theorem finiteMax_at (n : ℕ) (f : Fin (n+1) → ScalarMap P) (w : Tensor P) :
    CellReductionCredit.scalarAt (finiteMax n f) w = ⨆ i, CellReductionCredit.scalarAt (f i) w := by
  induction n with
  | zero => simp [finiteMax]
  | succ n ih =>
    rw [finiteMax,maximum_eval,ih]
    let g : Fin (n+2) → ℝ := fun i => scalarAt (f i) w
    let t : Fin (n+1) → ℝ := fun i => scalarAt (f i.succ) w
    change max (g 0) (⨆ i, t i) = ⨆ i, g i
    have bg := (Set.finite_range g).bddAbove
    have bt := (Set.finite_range t).bddAbove
    apply le_antisymm
    · apply max_le
      · exact le_ciSup bg (0 : Fin (n+2))
      · apply ciSup_le
        exact fun i => le_ciSup bg i.succ
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_max_left _ _
      · exact (le_ciSup bt j).trans (le_max_right _ _)

variable {n k : ℕ} {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)
    (model : InstanceModel.Layout n) (data : TensorMap [P] [InstanceModel.Data model])
    (credits : Fin l.patchCount → ℤ × ℤ)

local notation "O" => staticLocalOperands l v model data

variable (w : (O).certificate.witness)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w.val = D.mesh)
    (actuator : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)

local notation "J" => fun K : Fin D.mesh.count => (Fin.cast (Eq.symm (congrArg CellMesh.count same)) K : Fin n)
local notation "D₀" => l.withCharges w.val D same
local notation "R" => l.decodeWithPins w.val D same
local notation "L" => p.axes l w.val D same
local notation "A" => AssemblyCellBlocks.decodeAssembly (D := D₀) L (v.blockTables l w.val D same) actuator
local notation "Q" => AssemblyCouplingPacked.decode (v.couplingLayout l w.val D same) w.val

private theorem pairLabels_at (K : Fin D.mesh.count) :
    (R).pairSlackLabels K = slackLabels l (J K) := by
  rcases D with ⟨cert,pieces,bounds,given,hess,labels,order,mesh,rows,data,errors,
    charges,pins,actuators,coercivity,form,pinWeight⟩
  change l.toLayout.mesh w.val = mesh at same
  subst mesh
  rfl

private theorem pairMargin_at (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    scalarAt (pairMargin l (J K) ι) w.val =
      if ι ∈ (R).pairSlackLabels K then (R).pairSlackWeight K ι else 0 := by
  rw [pairMargin_eval, pairLabels_at]
  have transport : (R).pairSlackWeight K ι = (l.pairSlack w.val).weightAt (J K) ι := by
    rcases D with ⟨cert,pieces,bounds,given,hess,labels,order,mesh,rows,data,errors,
      charges,pins,actuators,coercivity,form,pinWeight⟩
    change l.toLayout.mesh w.val = mesh at same
    subst mesh
    rfl
  rw [transport]
  split_ifs with h
  · rfl
  · unfold EntryChargeData.PairSlackTables.weightAt
    apply Finset.sum_eq_zero
    intro j _
    have ne : (l.slackLabel (J K) j).val ≠ ι := by
      intro eq
      apply h
      unfold slackLabels
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, eq⟩
    change (if (l.slackLabel (J K) j).val = ι then _ else 0) = (0 : ℝ)
    rw [ite_eq_right ne]

private theorem bandWeight_at (K : Fin D.mesh.count) (ι : ℤ × ℤ) (j : Fin 12) :
    scalarAt (bandWeight l v (J K) ι j) w.val = ((A).blocks K).bandWeight ι j := by
  let K₀ : Fin n := J K
  let s := p.cell l.rowCount K₀
  let t : Tensor (Mat (Fintype.card s.modes) 12) := (v.blockTables l w.val D same K).bandWeight
  change scalarAt (bandWeight l v K₀ ι j) w.val = realColumn s t j ι
  rcases D with ⟨cert,pieces,bounds,given,hess,labels,order,mesh,rows,data,errors,
    charges,pins,actuators,coercivity,form,pinWeight⟩
  change l.toLayout.mesh w.val = mesh at same
  subst mesh
  by_cases h : ι ∈ p.modes K₀
  · rw [bandWeight, dite_eq_left h, entry_eval]
    change read (v.blocks.pipeMaps
      (TreeCandidate.Packed.realMatrix (AssemblyEntryChecksNative.nativeBlockOffset l p K₀ 6))) w.val
      (pairCoord (p.modeIndex K₀ ⟨ι,h⟩) j) = _
    rw [read_pipeMaps, realColumn, AssemblyCellBlocks.CellAxes.lookup_of_mem _ _ _ h]
    rfl
  · rw [bandWeight, dite_eq_right h, constant_eval, realColumn,
      AssemblyCellBlocks.CellAxes.lookup_of_not_mem _ _ _ h]
    rfl

private theorem creditChargeMap_at (ι : ℤ × ℤ)
    (order : D.azimuthOrder = shift.rows.azimuthOrder) :
    scalarAt (creditChargeMap l ι) w.val = creditCap R ι := by
  rcases D with ⟨cert,pieces,bounds,given,hess,labels,m,mesh,rows,data,errors,
    charges,pins,actuators,coercivity,form,pinWeight⟩
  change l.toLayout.mesh w.val = mesh at same
  subst mesh
  change m = shift.rows.azimuthOrder at order
  subst m
  simp only [creditChargeMap,finiteSum_eval,List.map_ofFn,List.sum_ofFn,Function.comp_apply,creditCap]
  apply Finset.sum_congr rfl
  intro j _
  let h := labelHarmonic shift.rows.azimuthOrder ι = flipLabel (l.patch j).label ∨
    labelHarmonic shift.rows.azimuthOrder ι = -(flipLabel (l.patch j).label)
  change scalarAt (if h then (l.patch j).charge else CellReductionCredit.constant 0) w.val =
    if h then scalarAt (l.patch j).charge w.val else 0
  by_cases hp : h
  · rw [ite_eq_left hp,ite_eq_left hp]
  · rw [ite_eq_right hp,ite_eq_right hp,constant_eval,Int.cast_zero]

theorem cornerStaticSupport_at (K : Fin D.mesh.count) :
    exteriorSupport A Q (fun j => credits (TreeCandidate.Packed.creditIndex l w.val D same j)) K =
      staticExteriorSupport l v credits (J K) := by
  unfold exteriorSupport staticExteriorSupport coupledLabels
  dsimp only
  rw [AssemblyGamma.resolved_at_native l w.val D same K, AssemblyGamma.band_at_native l w.val D same K,
    coverLeakModes_at l v w.val D same K actuator, coverHarmonics_at l v w.val D same K,
    pairLabels_at l v model data w D same K]
  rw [show ((Q).potential K).groupPartners = coverGroupPartners l v (J K) from
    funext fun i => coverGroupPartners_at l v w.val D same K i]
  have creditAt : creditSupport R (fun j => credits (TreeCandidate.Packed.creditIndex l w.val D same j)) =
      Finset.univ.biUnion (fun j => {credits j,-credits j}) := by
    rcases D with ⟨cert,pieces,bounds,given,hess,labels,order,mesh,rows,data,errors,
      charges,pins,actuators,coercivity,form,pinWeight⟩
    change l.toLayout.mesh w.val = mesh at same
    subst mesh
    rfl
  rw [creditAt]
  rfl

variable (h : (O).Matches w.val A Q J)

include h in
theorem bandDemandMap_at (K : Fin D.mesh.count) (ι : ℤ × ℤ) (j : Fin 3) :
    scalarAt (bandDemandMap l v model data (J K) ι j) w.val = bandDemand A Q K ι j := by
  have curl := localCurl_at (D := D₀) («R» := R) («A» := A) («Q» := Q) O w J h K ι
  have grad := localGrad_at (D := D₀) («R» := R) («A» := A) («Q» := Q) O w J h K ι
  have bandWeightAt := bandWeight_at l v model data w D same actuator K ι
  have pair := pairMargin_at l v model data w D same K ι
  have curlCap : scalarAt ((O).mode (J K) ι 11) w.val = ((A).blocks K).bandCurlAllowance ι :=
    h.mode K ι 3
  have velCap : scalarAt ((O).mode (J K) ι 12) w.val = ((A).blocks K).bandVelAllowance ι :=
    h.mode K ι 4
  fin_cases j <;>
    simp only [bandDemandMap,bandDemand,bandCurlDemand,bandGradDemand,bandVelDemand,binary_eval,
      Arithmetic.scalar,h.header,curl,grad,finiteMax_at,gradCostMap_at,bandWeightAt,pair,curlCap,velCap,
      Matrix.cons_val_zero',Matrix.cons_val_succ',Fin.isValue] <;> rfl

private theorem exteriorGuard_at (w : Tensor P) (guard : Prop) [Decidable guard]
    (yes no : ScalarMap P) :
    scalarAt (if guard then yes else no) w = if guard then scalarAt yes w else scalarAt no w :=
  apply_ite (fun r : ScalarMap P => scalarAt r w) guard yes no

set_option maxHeartbeats 1500000 in
include h in
theorem exteriorDemandMap_at (K : Fin D.mesh.count) (ι : ℤ × ℤ) (j : Fin 3)
    (order : D.azimuthOrder = shift.rows.azimuthOrder) :
    scalarAt (exteriorDemandMap l v model data (J K) ι j) w.val = exteriorDemand A Q K ι j := by
  have curl := localCurl_at (D := D₀) («R» := R) («A» := A) («Q» := Q) O w J h K ι
  have grad := localGrad_at (D := D₀) («R» := R) («A» := A) («Q» := Q) O w J h K ι
  have leakCurl : scalarAt ((O).mode (J K) ι 0) w.val = ((A).blocks K).leakCurl ι :=
    staticModeCost_at l v w.val D same K ι 0
  have leakVel : scalarAt ((O).mode (J K) ι 1) w.val = ((A).blocks K).leakVel ι :=
    staticModeCost_at l v w.val D same K ι 1
  have leakStrain : scalarAt ((O).mode (J K) ι 2) w.val = ((A).blocks K).leakStrain ι :=
    staticModeCost_at l v w.val D same K ι 2
  let q := (Q).potential K
  have partner (i : Fin q.groupCount) := coverGroupPartners_at l v w.val D same K i
  have lengthAt : scalarAt ((O).header (J K) 0) w.val = q.length := h.header K 0
  have epsAt : scalarAt ((O).header (J K) 1) w.val = q.epsLength := h.header K 1
  have strainAt : scalarAt ((O).header (J K) 4) w.val = q.highStrain := h.header K 4
  have gradAt : scalarAt ((O).header (J K) 5) w.val = q.highGrad := h.header K 5
  have curlYoung : scalarAt ((O).header (J K) 6) w.val = q.youngCurl := h.header K 6
  have strainYoung : scalarAt ((O).header (J K) 7) w.val = q.youngStrain := h.header K 7
  have velYoung : scalarAt ((O).header (J K) 8) w.val = q.youngVel := h.header K 8
  let groups := (v.couplingCodes (J K)).groups
  have groupStrainAt (i : Fin groups) :
      scalarAt ((O).group (J K) i.val 0) w.val = q.groupStrain i := h.group K i 0
  have groupGradAt (i : Fin groups) :
      scalarAt ((O).group (J K) i.val 1) w.val = q.groupGrad i := h.group K i 1
  have groupBalanceAt (i : Fin groups) :
      scalarAt ((O).group (J K) i.val 2) w.val = q.groupBalance i := h.group K i 2
  have groupKappaAt (i : Fin groups) :
      scalarAt ((O).group (J K) i.val 4) w.val = q.groupKappa i := h.group K i 4
  have leak := coverLeakModes_at l v w.val D same K actuator
  have harmonic := coverHarmonics_at l v w.val D same K
  have resolved := AssemblyGamma.resolved_at_native l w.val D same K
  fin_cases j
  all_goals
    simp only [exteriorDemandMap,exteriorDemand,exteriorCurl,exteriorGrad,
      Matrix.cons_val_zero',Matrix.cons_val_succ']
    simp only [partner,← leak,← harmonic,← resolved]
    simp only [binary_eval,Arithmetic.scalar,exteriorGuard_at,constant_eval,
      finiteSum_eval,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    simp only [lengthAt,epsAt,strainAt,gradAt,curlYoung,strainYoung,velYoung,
      groupStrainAt,groupGradAt,groupBalanceAt,groupKappaAt,curl,grad,gradCostMap_at,
      pairMargin_at l v model data w D same K ι,creditChargeMap_at l v model data w D same ι order,
      leakCurl,leakVel,leakStrain,Int.cast_zero,Int.cast_ofNat]
    rfl


end
end AlpogeBuckmaster.Translation.AssemblyPotential.Packed
