import bridge.Cover
import bridge.Mesh
import NumericalCertificates.Auxiliary.Shared

namespace NonUniqueEuler.Verify.Contract.Cover

open NumericalCertificates.Auxiliary

open NumericalCertificates

/-- Project the six rational pairs of each cover cell from the common ledger. -/
noncomputable def obligation {l : Layout} (run : RunLayout l) (item : Item) : Obligation (Master l) where
  parameter := Data run.size
  inputs := Tests
  claim := certificate item run.size
  witnessMap := .bind (gather .here fun c : Coord [run.size, 6, 2] =>
    masterIndex (Field.cell (run.cell (c 0)) (c 1)) (c 2))
    (.ret (.cons .here .nil))

end NonUniqueEuler.Verify.Contract.Cover
