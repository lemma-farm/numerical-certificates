import bridge.Query
import bridge.Mesh
import NumericalCertificates.Auxiliary.Shared

namespace NonUniqueEuler.Verify.Contract.Query

open NumericalCertificates.Auxiliary

open NumericalCertificates

private def reForm {l : Layout} (q : SpectralQuery l) : Fin 6 → RatForm l :=
  ![.field (.cell q.cell 2), .field (.cell q.cell 3), .field (.vertex q.first),
    .field (.vertex q.last), .field (.lambda q.id 0), .field (.lambda q.id 1)]

private def imForm {l : Layout} (q : SpectralQuery l) : Fin 6 → RatForm l :=
  ![.field (.cell q.cell 4), .field (.cell q.cell 5), .literal 0,
    .literal 0, .field (.lambda q.id 2), .field (.lambda q.id 3)]

/-- Segments and junctions both read their contour and spectral rectangle from the master tensor. -/
noncomputable def obligation {l : Layout} (q : SpectralQuery l) : Obligation (Master l) :=
  ⟨Data, Tests, certificate, projectComplex (fun c => reForm q (c 0)) (fun c => imForm q (c 0))⟩

end NonUniqueEuler.Verify.Contract.Query
