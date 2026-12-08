import bridge.Contour
import bridge.Mesh
import NumericalCertificates.Auxiliary.Shared

/-! Contour sign and winding obligations in the shared Euler witness. -/

namespace NonUniqueEuler.Verify.Contract.Contour

open NumericalCertificates.Auxiliary

open NumericalCertificates ContourDSL

def lowerFace {l : Layout} (q : SpectralQuery l) : Field l :=
  Field.finalEvans q.id (if q.sign.realAxis then 0 else 2)

def upperFace {l : Layout} (q : SpectralQuery l) : Field l :=
  Field.finalEvans q.id (if q.sign.realAxis then 1 else 3)

/-- Read the signed component from the same final box as the Evans query. -/
noncomputable def signObligation {l : Layout} (q : SpectralQuery l) : Obligation (Master l) where
  parameter := C0
  inputs := []
  claim := boxSign q.sign
  witnessMap := projectComplex (fun _ => .field (lowerFace q)) (fun _ => .field (upperFace q))

/-- The indicator uses exactly the bit which selects the corresponding junction sign. -/
def indicator {l : Layout} (r : RunLayout l) (c : Fin r.size) (i : ℕ) : ℤ :=
  if h : i < r.segments c then
    if r.below c ⟨i, h⟩ then 1 else 0
  else 0

/-- The row orientations and indicators are structural data from the same contour layout. -/
noncomputable def windingObligation {l : Layout} (r : RunLayout l) (c : Fin r.size) :
    Obligation (Master l) where
  parameter := WindingData (r.segments c)
  inputs := []
  claim := windingOne (r.segments c)
  witnessMap := projectInt
    (fun ij => .literal (windingData (r.segments c) (r.path c).kind (indicator r c) ij))

end NonUniqueEuler.Verify.Contract.Contour
