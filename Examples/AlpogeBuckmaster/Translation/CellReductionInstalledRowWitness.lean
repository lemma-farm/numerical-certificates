import Translation.CellReductionInstalledModel

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates CellCalculusRecord
open private reductionRowWitness_val from Translation.CellCalculusRecordReduction
noncomputable section

variable {n width c e m extra : ℕ} {s : InstanceData.Reduction.Layout n width c e m}

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1000000 in
/-- The original row certificate carried by the installed witness has the
value read by the installed record's row projection. -/
theorem installedRowWitness_agrees (l : Record s extra)
    (rows : ResolvedCoefficientRows (Data s extra) (InstanceData.Reduction.rowLayout s).rowShift)
    (basis : BasisFields (Data s extra) n)
    (pivots : ParameterSlices (installedRecord s extra l).toLayout)
    (w : (completeCellCertificate (s := s) (extra := extra) l rows basis pivots).witness) :
    ∃ row : (RowShift.certificate (InstanceData.Reduction.rowLayout s).rowShift).witness,
      row.val = (installedRecord s extra l).toLayout.rowData w.val := by
  let u := originalWitness (s := s) (extra := extra) pivots (installedWitness (s := s) (extra := extra) w)
  let r := reductionWitness u
  let row := reductionRowWitness s r
  have e := (reductionRowWitness_val s r).trans (reductionRowView_eval s r.val).symm
  refine ⟨row,?_⟩
  change row.val = read (rowInput s extra) u.val
  rw [rowInput_eval u]
  exact e

end
end AlpogeBuckmaster.Translation.CellReduction
