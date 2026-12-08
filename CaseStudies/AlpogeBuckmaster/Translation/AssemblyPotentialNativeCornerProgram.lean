import Translation.AssemblyPotentialNativeCornerBudgets
import Translation.AssemblyPotentialNativeCornerTest
import Translation.CellReductionChargeCertificate
import Translation.CellReductionCreditScalar

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open CellReductionCredit
open private cornerScalar from Certificate.EntryChargeTableChecks
open private cornerScalar_eval from Translation.CellReductionChargeCertificate
open private withInputs inputRefs liftRefs withBound from NumericalCertificates.DSL
open private chargeCorner chargeField bandDemand exteriorDemand from Translation.AssemblyPotentialNativeCornerBudgets
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 1000000

@[simp] theorem chargeCornerMap_at (corners : TensorMap [P] [EntryChargeData.CornerTable rows])
    (row : Fin rows) (field : Fin 3) (corner : Fin 4) (w : Tensor P) :
    scalarAt (chargeCornerMap corners row field corner) w =
      CellCalculusRecord.project corners w (SignedTree.formCoord row (chargeField field) corner) := by
  unfold scalarAt chargeCornerMap
  rw [TensorMap.pipeMaps_eval,CellCalculusRecord.projection_tuple corners w]
  simp only [TensorMap.eval,withInputs,inputRefs,liftRefs,withBound,selectTensors,Tuple.get,cornerScalar_eval,chargeField]

theorem cornerBudgetRegion_sound (rs : List (Region P [R0])) (w : (CellReductionCredit.scalarCertificate rs).witness)
    (corners : TensorMap [P] [EntryChargeData.CornerTable rows]) (row : Fin rows)
    (field : Fin 3) (corner : Fin 4) (demand : ScalarMap P)
    (test : cornerBudgetRegion corners row field corner demand ∈ rs) :
    scalarAt demand w.val ≤ CellCalculusRecord.project corners w.val
      (SignedTree.formCoord row (chargeField field) corner) := by
  rw [← chargeCornerMap_at]
  exact (CreditEval.weakOrder_iff _ _).mp
    (weak_of_witness rs w demand (chargeCornerMap corners row field corner) test)

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
  (D : CellLayerData k U e m)

/-- Lists of fixed comparisons can build both corner checks using the same
original charge tensor at each cell. -/
theorem cornerBudgets_of_witness (rs : List (Region P [R0])) (w : (CellReductionCredit.scalarCertificate rs).witness)
    (same : l.toLayout.mesh w.val = D.mesh)
    {A : AssemblyEntry (l.withCharges w.val D same) (l.decodeWithPins w.val D same)}
    {Q : CouplingEntries (l.withCharges w.val D same) (l.decodeWithPins w.val D same)}
    (credit : Fin (l.decodeWithPins w.val D same).creditCount → ℤ × ℤ)
    (band : ∀ K, D.mesh.band K → Fin 3 → ScalarMap P)
    (ext : ∀ K, exteriorSupport A Q credit K → Fin 3 → ScalarMap P)
    (band_at : ∀ K ι j, scalarAt (band K ι j) w.val = bandDemand A Q K ι.val j)
    (ext_at : ∀ K ι j, scalarAt (ext K ι j) w.val = exteriorDemand A Q K ι.val j)
    (testedBand : ∀ K ι j x, cornerBudgetRegion
      (l.chargeCorners (K.cast (congrArg CellMesh.count same).symm))
      (EntryChargeData.classRow l.chargeKey ι.val) j x (band K ι j) ∈ rs)
    (testedExt : ∀ K ι j x, cornerBudgetRegion
      (l.chargeCorners (K.cast (congrArg CellMesh.count same).symm))
      (EntryChargeData.classRow l.chargeKey ι.val) j x (ext K ι j) ∈ rs)
    (testedDefault : ∀ (K : Fin D.mesh.count) j x, cornerBudgetRegion
      (l.chargeCorners (K.cast (congrArg CellMesh.count same).symm)) 0 j x (constant 0) ∈ rs)
    (testedOff : ∀ (K : Fin D.mesh.count) (i : Fin l.chargeRows),
      l.chargeKey i ∉ D.mesh.resolved K → l.chargeKey i ∉ D.mesh.band K →
      l.chargeKey i ∉ exteriorSupport A Q credit K → ∀ j x, cornerBudgetRegion
      (l.chargeCorners (K.cast (congrArg CellMesh.count same).symm)) i.succ j x (constant 0) ∈ rs) :
    CornerBudgetChecks l w.val D same A Q credit := by
  constructor
  · intro K ι j x
    rw [← band_at K ι j]
    exact cornerBudgetRegion_sound rs w _ _ _ _ _ (testedBand K ι j x)
  · intro K ι j x
    rw [← ext_at K ι j]
    exact cornerBudgetRegion_sound rs w _ _ _ _ _ (testedExt K ι j x)
  · intro K j x
    have h := cornerBudgetRegion_sound rs w _ _ _ _ _ (testedDefault K j x)
    rw [constant_eval, Int.cast_zero] at h
    exact h
  · intro K i hr hb he j x
    have h := cornerBudgetRegion_sound rs w _ _ _ _ _ (testedOff K i hr hb he j x)
    rw [constant_eval, Int.cast_zero] at h
    exact h

end
end AlpogeBuckmaster.Translation.AssemblyPotential
