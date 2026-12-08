import bridge.Layout
import bridge.Coefficients

namespace NonUniqueEuler.Verify.Contract
open NumericalCertificates CoefficientContract

noncomputable section

/-- Interpret the four faces of one rectangle from the shared rational tensor. -/
def readBox {l : Layout} (w : Tensor (Master l)) (f : Face → Field l) : ClosedBox :=
  ⟨⟨read w (f 0), read w (f 2)⟩, ⟨read w (f 1), read w (f 3)⟩⟩

/-- The circulation is real and ranges over the full cell. -/
def circulationBox {l : Layout} (w : Tensor (Master l)) (c : Fin l.cells) : ClosedBox :=
  ⟨(read w (Field.cell c 0) : ℂ), (read w (Field.cell c 1) : ℂ)⟩

def spectralBox {l : Layout} (w : Tensor (Master l)) (q : Fin l.queries) : ClosedBox :=
  readBox w (Field.lambda q)

def evansBox {l : Layout} (w : Tensor (Master l)) (q : Fin l.queries) : ClosedBox :=
  readBox w (Field.finalEvans q)

def readState {l : Layout} (w : Tensor (Master l)) (f : StateFace → Field l) : ClosedBox × ClosedBox :=
  (readBox w (fun j => f (valueFace j)), readBox w (fun j => f (slopeFace j)))

end
end NonUniqueEuler.Verify.Contract
