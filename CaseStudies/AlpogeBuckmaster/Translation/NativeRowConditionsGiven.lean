import Claims

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open Breakdown.CertCell

/-- The row and gauge conditions on the exact seven-record input. -/
structure RowConditionsGiven (I : AlpogeBuckmaster.Inputs) : Prop where
  tree_rows : Assembly.TreeRowConditions I.D I.R I.N.globalError I.T I.Y.rows
  gauge_keys : I.T.GaugeKeyConditions
  real_keys : I.T.RealKeyConditions
  gauge_transport : I.T.GaugeRowTransport I.Y.rows.rowVec

end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
