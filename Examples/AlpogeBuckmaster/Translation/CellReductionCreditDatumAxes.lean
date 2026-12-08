import Translation.CellCalculusLayout

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
noncomputable section

/-- The layout parameters that determine the type of a cell datum. -/
structure DatumAxes where
  modes : Finset ℤ
  volumeDegree : ℕ
  sideDegree : ℕ
  sideCount : ℕ
  pressureCount : ℕ
  cornerCount : ℕ

def DatumAxes.ofLayout (L : CellLayout) : DatumAxes :=
  ⟨L.modes,L.degCoef,L.degSide,L.segCount,L.presCount,L.cornerCount⟩

abbrev DatumAxes.Datum (a : DatumAxes) :=
  CellDatum a.modes a.volumeDegree a.sideDegree a.sideCount a.pressureCount a.cornerCount

theorem layoutAxes (s : RowShift.Layout n) (u v : Tensor (RowShift.Data s))
    (K : Fin n) (i : ℤ × ℤ) :
    DatumAxes.ofLayout (CellCalculusLayout.layout s u K i) =
      DatumAxes.ofLayout (CellCalculusLayout.layout s v K i) := by
  simp only [DatumAxes.ofLayout,CellCalculusLayout.layout,CellCalculusLayout.modeLayout,
    CellCalculusLayout.mesh,CellMesh.decodeMesh]

end
end AlpogeBuckmaster.Translation.CellReductionCredit
