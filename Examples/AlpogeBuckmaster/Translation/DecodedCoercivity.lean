import Auxiliary.RowShift
import Translation.ShiftNumbers

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
noncomputable section

/-- Install the coercivity scalars on the same data as the shift decoder.
Each piece keeps its weight functions and uses the shared mode coefficient. -/
def withCoercivityData (s : Layout) (w : Tensor (Data s))
    (D : CellLayerData s.chart.parameters C nE nM) : CellLayerData s.chart.parameters C nE nM :=
  let d := withShiftData s w D
  let v (f : ScalarField) := packedEntry w 0 f.column
  {d with
    cert := {d.cert with coerciveL2 := v .coerciveL2, coercivePin := v .coercivePin}
    pieces := fun q => {d.pieces q with cμ := v .cMu}
    coercivity := v .coercivity
    pinWeight := v .pinWeight}

def withCoercivityNumbers (s : Layout) (w : Tensor (Data s)) (N : CoerciveNumbers) :
    CoerciveNumbers :=
  let v (f : ScalarField) := packedEntry w 0 f.column
  {N with epsSup := v .epsSup, epsGradSup := v .epsGradSup, ratio := v .ratio}

/-- Both top-level coercivity bounds hold on the decoded paper data. -/
theorem coercivity_bounds (s : Layout) (w : (certificate s).witness)
    (D : CellLayerData s.chart.parameters C nE nM) (N : CoerciveNumbers) :
    let d := withCoercivityData s w.val D
    let ν := withCoercivityNumbers s w.val N
    Real.sqrt ((1 + ν.epsSup + ν.epsGradSup / Real.sqrt d.cert.weight) ^ 2 / d.coercivity
      + ν.ratio / (d.pieces 0).cμ) / Real.sqrt d.coercivity ≤ d.cert.coerciveL2 ∧
    Real.sqrt (d.pinWeight / d.coercivity) ≤ d.cert.coercivePin := by
  let scalars := scalarWitness s w
  have entry (f : ScalarField) : scalarValue scalars.val f = packedEntry w.val 0 f.column :=
    scalarData_value s w.val f
  dsimp only [withCoercivityData, withCoercivityNumbers, withShiftData]
  constructor
  · simpa only [entry] using coerciveL2_of_scalar_witness scalars
  · simpa only [entry] using coercivePin_of_scalar_witness scalars

end
end AlpogeBuckmaster.Translation.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.RowShift
open Breakdown.CertCell Breakdown.CellLayerSystem ShiftEnclosure

/-- The coercivity data can also be read from the shared row and shift witness. -/
theorem coercivity_bounds (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.shift.chart.parameters C nE nM) (N : CoerciveNumbers) :
    let v := shiftData s w.val
    let d := withCoercivityData s.shift v D
    let ν := withCoercivityNumbers s.shift v N
    Real.sqrt ((1 + ν.epsSup + ν.epsGradSup / Real.sqrt d.cert.weight) ^ 2 / d.coercivity
      + ν.ratio / (d.pieces 0).cμ) / Real.sqrt d.coercivity ≤ d.cert.coerciveL2 ∧
    Real.sqrt (d.pinWeight / d.coercivity) ≤ d.cert.coercivePin :=
  ShiftEnclosure.coercivity_bounds s.shift (shiftWitness s w) D N

end AlpogeBuckmaster.Translation.RowShift
