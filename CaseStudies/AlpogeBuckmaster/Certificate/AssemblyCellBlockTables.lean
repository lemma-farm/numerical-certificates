import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks
open NumericalCertificates RealNode ComplexNode

/-- All cell-block matrices and coefficient tables share the same variable,
row, and mode axes. The last two axes of a field are its polynomial degrees. -/
structure CellTables (vars rows modes degree tailDegree : ℕ) where
  potentialKept : Tensor (CMat vars vars)
  pairingKept : Tensor (CMat vars vars)
  rowMap : Tensor (CMat rows vars)
  rowWeight : Tensor (CMat rows rows)
  rowFull : Tensor (CMat rows rows)
  rowInverse : Tensor (CMat rows rows)
  rowLabels : Tensor ⟨.int, [rows, 2]⟩
  rowTests : Fin rows → ℕ
  bandWeight : Tensor (Mat modes 12)
  potentialSource : Tensor ⟨.complex, [modes, vars, 12, degree + 1, degree + 1]⟩
  pairingSource : Tensor ⟨.complex, [modes, vars, 12, degree + 1, degree + 1]⟩
  bandMap : Tensor ⟨.complex, [modes, vars, 12, degree + 1, degree + 1]⟩
  rowBand : Tensor ⟨.complex, [modes, rows, 12, degree + 1, degree + 1]⟩
  rowTail : Tensor ⟨.complex, [modes, rows, 12, tailDegree + 1, tailDegree + 1]⟩
  /-- Leak and actuator membership bits, in that order. -/
  labelFlags : Tensor ⟨.int, [modes, 2]⟩
  /-- The two floors come from the cell leaves. This table contains the
  remaining eight budget terms in the paper's field order. -/
  tailBudget : Tensor (Mat modes 8)
  /-- Leak charges, potential costs, pairing cost, row costs, leak weight,
  frequency cost, and the two band allowances in the order of the decoder. -/
  modeScalars : Tensor (Mat modes 13)
  /-- Band slack, κ cost, actuator cost and error, error and deactivation
  costs, and long low- and high-mode costs. -/
  cellScalars : Tensor (Vec 8)

end AlpogeBuckmaster.Translation.AssemblyCellBlocks
