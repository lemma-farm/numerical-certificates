import Claims
import Translation.TreeRowConditions

namespace AlpogeBuckmaster.Translation.TreeRowConditions
open Breakdown.CertCell Assembly CellCalculus

/-- The three gauge clauses for one decoded signed row layout. -/
def DecodedGaugeChecks {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (p : TreeCandidate.Layout R) (d : TreeCandidate.Tables p) (r : RowLayout p d) : Prop :=
  let T := TreeCandidate.decode p d
  let rows := decodeRows p d r
  T.GaugeKeyConditions ∧ T.RealKeyConditions ∧ T.GaugeRowTransport rows.rowVec

/-- Each datum has an accounted reason on this exact decoded row layout. -/
def DecodedReasons {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (p : TreeCandidate.Layout R) (d : TreeCandidate.Tables p) (r : RowLayout p d) : Prop :=
  ∀ K b, (decodeRows p d r).Accounted K b

end AlpogeBuckmaster.Translation.TreeRowConditions

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open Breakdown.CertCell

/-- The row and gauge conditions on the exact seven-record input. -/
structure RowConditionsGiven (I : AlpogeBuckmaster.Inputs) : Prop where
  tree_rows : Assembly.TreeRowConditions I.D I.R I.N.globalError I.T I.Y.rows
  gauge_keys : I.T.GaugeKeyConditions
  real_keys : I.T.RealKeyConditions
  gauge_transport : I.T.GaugeRowTransport I.Y.rows.rowVec

end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
