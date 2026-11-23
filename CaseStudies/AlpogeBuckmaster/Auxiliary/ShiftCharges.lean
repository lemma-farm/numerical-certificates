import Auxiliary.ScalarBounds
import Auxiliary.ShiftScalars

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates
noncomputable section

theorem shift_charge_bound (s : Layout) (w : (certificate s).witness) (form : Bool) :
    let v := fun (f : ScalarField) => packedEntry w.val 0 f.column
    shiftCharge form (v .weight) (v .centreGrad) (v .centreSup) (v .boxGrad) (v .boxSup) ≤
      v (if form then .formShift else .gapSize) := by
  have eq (f : ScalarField) : scalarValue (scalarWitness s w).val f = packedEntry w.val 0 f.column :=
    scalarData_value s w.val f
  simpa only [eq] using scalar_charge form (scalarWitness s w)

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
