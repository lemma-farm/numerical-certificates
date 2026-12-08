import Translation.ModeCoverPackedPieces
import Translation.WeightEnclosureReductionSamples

namespace AlpogeBuckmaster.Translation.ModeCoverPieceReplay

open NumericalCertificates RealNode ComplexNode InstanceData CoefficientEnclosure
open WeightEnclosure WeightEnclosure.Cumulative
open ModeCover (Parameter harmonicTable)
open ModeCoverLabels (Layout)
open Breakdown Breakdown.CertCell Breakdown.CertCell.TailBand Breakdown.CellReduction.Instantiation
open Breakdown.CellLayerSystem
noncomputable section

set_option maxHeartbeats 1100000 in
def reductionSources_links (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label)
    (v : (certificate s p reps).witness)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) (cover : Layout e m)
    (project : TensorMap [P] [Reduction.Data s]) (w : Tensor P)
    (hproject : project.eval (.cons w .nil) = .cons v.val .nil) :
    let d := Reduction.decodedData s v.val reps D count B
    let X := Reduction.paperInstance s v.val
    let V := withWeightBounds s.weights.weights s.weights.bounds (Reduction.weightData s v.val) d X.epsFrame X.muFrame
    SourceLinks w V (harmonicTable cover)
      (packedSources s project (harmonicTable cover).label (harmonicCatalog s reps)) := by
  intro d X V
  have hs (q : Parameter V) := exists_seed s (baseWitness s p v) reps D count B q.val q.property
  apply packedSources_links s project cover (harmonicCatalog s reps) w v.val V (fun q => (hs q).choose)
  · exact hproject
  · exact fun q => (hs q).choose_spec
  · intro q
    exact congrFun (period_from_shape s v.val reps D count B) q.val
  · intro q i
    rfl
  · intro q i
    rfl
  · intro q
    exact harmonicCatalog_checked s p v
  · intro q j β y
    fin_cases j <;> rfl

end
end AlpogeBuckmaster.Translation.ModeCoverPieceReplay
