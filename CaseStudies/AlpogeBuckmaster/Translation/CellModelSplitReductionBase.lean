import Translation.CellModelSplit
import Translation.InstanceDataReductionModel

namespace AlpogeBuckmaster.Translation.CellModelSplit
open NumericalCertificates Breakdown Breakdown.CertCell CellCalculus Breakdown.CellLayerSystem
open InstanceData InstanceData.Reduction
noncomputable section

set_option maxHeartbeats 1400000 in
/-- The signs of the installed error table follow from the common witness. -/
theorem reduction_error_signs (s : Layout n width c nE nM) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    let d := decodedData s w.val reps D count B
    ∀ K, ErrorSigns (d.modelErrors K) := by
  intro d
  let mv := modelWitness s w
  let pv := ModelLink.modelWitness (modelLayout s) s.weights s.forms (modes s) (modelPins s) mv
  let v := ModelCandidate.modelWitness (modelLayout s) pv
  have installed : InstanceModel.withModel s.model v.val d rfl = d := model_installed s w.val reps D count B
  have rawSigns : ∀ K, ErrorSigns ((InstanceModel.withModel s.model v.val d rfl).modelErrors K) := by
    intro K
    obtain ⟨a,b,c,e,f,g,h,i,_⟩ := InstanceModel.errors_nonneg s.model v d rfl K
    exact ⟨a,b,c,e,f,g,h,i⟩
  exact installed ▸ rawSigns

/-- The model closure and error signs for the cumulative reduction come from
the shared witness. Passing residual tests give the complete split with zero tails. -/
theorem of_reduction_checks (s : Layout n width c nE nM) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (checks : Checks (decodedData s w.val reps D count B))
    (cut : Fin n → ℕ) :
    let d := decodedData s w.val reps D count B
    ∀ K, IsCellModelSplit d.mesh.box d.azimuthOrder K (d.mesh.maxVolumeDeg K) d.given d.givenHess
      d.model (d.modelErrors K) zeroHigh (zeroLong (cut K)) :=
  of_checks _ cut (model_facts s w.val reps D count B) (reduction_error_signs s w reps D count B) checks

end
end AlpogeBuckmaster.Translation.CellModelSplit
