import Translation.AssemblyPotentialNativeCharges
import Translation.AssemblyPotentialCharges
import Translation.CellCalculusRecordPins

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Assembly CellCalculus
open NumericalCertificates CellCalculusRecord
open AssemblyRows (WeakMargins)
open Classical
noncomputable section

private def chargeField (j : Fin 3) : Fin 7 := j.natAdd 4

private def entryField (r : TailBand.EntryCharges) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![r.curlCharge p,r.gradCharge p,r.velCharge p]

private def bandDemand {D : CellLayerData k U e m} {R : CellCalculusEntry D}
    (A : AssemblyEntry D R) (Q : CouplingEntries D R) (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    Fin 3 → ℝ :=
  ![bandCurlDemand A Q K ι,bandGradDemand A Q K ι,bandVelDemand A Q K ι]

private def creditCap {D : CellLayerData k U e m} (R : CellCalculusEntry D) (ι : ℤ × ℤ) : ℝ :=
  ∑ j, if labelHarmonic D.azimuthOrder ι = flipLabel (R.creditPatch j).label ∨
      labelHarmonic D.azimuthOrder ι = -(flipLabel (R.creditPatch j).label)
    then (R.creditPatch j).chargeUpper else 0

private theorem creditDemand_le {D : CellLayerData k U e m} (R : CellCalculusEntry D)
    (patches : ∀ j, Bridge.IsCreditPatch (R.creditPatch j))
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    creditVelDemand D R K ι p ≤ creditCap R ι := by
  unfold creditVelDemand creditCap
  apply Finset.sum_le_sum
  intro j _
  have h := patches j
  split_ifs with hp hm hm
  · exact (h.charge_between p).2
  · exact False.elim (hm hp.1)
  · exact (h.charge_lower_pos.le.trans (h.charge_between p).1).trans (h.charge_between p).2
  · rfl

open private gradCost from Translation.AssemblyPotentialLocal
open private box_at from Translation.AssemblyPotentialNativeCharges

private def exteriorDemand {D : CellLayerData k U e m} {R : CellCalculusEntry D}
    (A : AssemblyEntry D R) (Q : CouplingEntries D R) (K : Fin D.mesh.count) (ι : ℤ × ℤ) : Fin 3 → ℝ :=
  let q := Q.potential K
  let b := A.blocks K
  ![exteriorCurl A Q K ι,exteriorGrad A Q K ι,
    (∑ i, if ι ∈ q.groupPartners i then q.groupKappa i / 2 * q.groupGrad i / (q.length * q.groupBalance i) else 0) +
      (if ι ∈ b.leakModes then b.leakVel ι else 0) +
      (if ∃ j ∈ D.mesh.resolved K, j - ι ∈ q.harmonicLabels
        then gradCost * (localGrad q ι / q.length + q.highGrad / q.youngStrain) else 0) +
      creditCap R ι]

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
  (D : CellLayerData k U e m) (same : l.toLayout.mesh w = D.mesh)

local notation "D₀" => l.withCharges w D same
local notation "R₀" => l.decodeWithPins w D same

private def chargeCorner (K : Fin D.mesh.count) (row : Fin (l.chargeRows + 1))
    (j : Fin 3) (x : Fin 4) : ℝ :=
  (l.charges w).corners (K.cast (congrArg CellMesh.count same).symm)
    (SignedTree.formCoord row (chargeField j) x)

private theorem entryCharges_at (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    (R₀).entryCharges K ι =
      (l.charges w).entryCharges (K.cast (congrArg CellMesh.count same).symm) (D.mesh.box K) ι := by
  have h {M : CellMesh} (f : Fields k M) (d : CellLayerData k U e m)
      (same : M = d.mesh) (K : Fin d.mesh.count) :
      ((f.toPaper d same).entryCharges K ι) =
        f.entryCharges (K.cast (congrArg CellMesh.count same).symm) ι := by
    subst M
    rfl
  change ((l.fields w D same).toPaper D₀ same).entryCharges K ι = _
  refine (h (l.fields w D same) D₀ same K).trans ?_
  let loc := K.cast (congrArg CellMesh.count same).symm
  change (l.charges w).entryCharges loc ((l.toLayout.mesh w).box loc) ι =
    (l.charges w).entryCharges loc (D.mesh.box K) ι
  rw [box_at same K]

private theorem corner_lower (K : Fin D.mesh.count) (valid : IsCellBox (D.mesh.box K))
    (ι : ℤ × ℤ) (j : Fin 3) (lower : ℝ)
    (h : ∀ x, lower ≤ chargeCorner l w D same K (EntryChargeData.classRow l.chargeKey ι) j x)
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
    lower ≤ entryField ((R₀).entryCharges K ι) p j := by
  let t := (l.charges w).corners (K.cast (congrArg CellMesh.count same).symm)
  let row := EntryChargeData.classRow l.chargeKey ι
  let upper : ℝ := ∑ x : Fin 4, |chargeCorner l w D same K row j x|
  have upper_for (x : Fin 4) : chargeCorner l w D same K row j x ≤ upper :=
    (le_abs_self _).trans (Finset.single_le_sum (fun y _ => abs_nonneg (chargeCorner l w D same K row j y))
      (Finset.mem_univ x))
  have bounds := EntryChargeData.fieldValue_bounds t row (chargeField j)
    valid.r_order.2 valid.z_order.2 hp fun x => ⟨h x,upper_for x⟩
  rw [entryCharges_at l w D same]
  fin_cases j <;> exact bounds.1

/-- The band and exterior inequalities reduce to comparisons at the four
corners of each actual entry-charge row. The credit charge uses its upper bound. -/
structure CornerBudgetChecks (A : AssemblyEntry D₀ R₀) (Q : CouplingEntries D₀ R₀)
    (creditLabel : Fin (R₀).creditCount → ℤ × ℤ) : Prop where
  band : ∀ K (ι : D.mesh.band K) j x, bandDemand A Q K ι.val j ≤
    chargeCorner l w D same K (EntryChargeData.classRow l.chargeKey ι.val) j x
  charged : ∀ K (ι : exteriorSupport A Q creditLabel K) j x, exteriorDemand A Q K ι.val j ≤
    chargeCorner l w D same K (EntryChargeData.classRow l.chargeKey ι.val) j x
  default : ∀ K j x, 0 ≤ chargeCorner l w D same K 0 j x
  uncharged : ∀ K (i : Fin l.chargeRows),
    l.chargeKey i ∉ D.mesh.resolved K → l.chargeKey i ∉ D.mesh.band K →
    l.chargeKey i ∉ exteriorSupport A Q creditLabel K →
    ∀ j x, 0 ≤ chargeCorner l w D same K i.succ j x

theorem CornerBudgetChecks.band_sound {A : AssemblyEntry D₀ R₀} {Q : CouplingEntries D₀ R₀}
    {creditLabel : Fin (R₀).creditCount → ℤ × ℤ}
    (h : CornerBudgetChecks l w D same A Q creditLabel) (mesh : IsCellMesh D.mesh)
    (K : Fin (D₀).mesh.count) (ι : (D₀).mesh.band K) (p : ℝ × ℝ) (hp : p ∈ ((D₀).mesh.box K).rect) :
    let r := (R₀).entryCharges K ι.val
    WeakMargins (![r.curlCharge p - bandCurlDemand A Q K ι.val,
      r.gradCharge p - bandGradDemand A Q K ι.val,r.velCharge p - bandVelDemand A Q K ι.val] : Fin 3 → ℝ) := by
  apply weakMargins_of_nonneg
  intro j
  have lower := corner_lower l w D same K (mesh.box_valid K) ι.val j _ (h.band K ι j) p hp
  fin_cases j <;> exact sub_nonneg.mpr lower

theorem CornerBudgetChecks.exterior_sound {A : AssemblyEntry D₀ R₀} {Q : CouplingEntries D₀ R₀}
    {creditLabel : Fin (R₀).creditCount → ℤ × ℤ}
    (h : CornerBudgetChecks l w D same A Q creditLabel) (mesh : IsCellMesh D.mesh)
    (patches : ∀ j, Bridge.IsCreditPatch ((R₀).creditPatch j)) :
    ExteriorChecks A Q creditLabel := by
  constructor
  · intro K ι p hp
    apply weakMargins_of_nonneg
    intro j
    have lower := corner_lower l w D same K (mesh.box_valid K) ι.val j _ (h.charged K ι j) p hp
    fin_cases j
    · exact sub_nonneg.mpr lower
    · exact sub_nonneg.mpr lower
    · apply sub_nonneg.mpr
      refine (le_trans ?_ lower)
      change exteriorVel A Q K ι.val p ≤ exteriorDemand A Q K ι.val 2
      unfold exteriorVel
      exact add_le_add (le_refl _) (creditDemand_le R₀ patches K ι.val p)
  · intro K ι hr hb he p hp
    apply weakMargins_of_nonneg
    intro j
    change 0 ≤ entryField ((R₀).entryCharges K ι) p j
    apply corner_lower l w D same K (mesh.box_valid K) ι j 0 _ p hp
    intro x
    by_cases found : ∃ i, l.chargeKey i = ι
    · obtain ⟨i,rfl⟩ := found
      rw [EntryChargeData.classRow_key]
      exact h.uncharged K i hr hb he j x
    · rw [EntryChargeData.classRow_default _ _ found]
      exact h.default K j x

end
end AlpogeBuckmaster.Translation.AssemblyPotential
