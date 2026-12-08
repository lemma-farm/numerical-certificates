import Translation.FrozenEnclosure
import Translation.FrozenEnclosureCandidateData

namespace AlpogeBuckmaster.Translation.FrozenEnclosureCandidate
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.GivenShape Breakdown.CertReduction
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout Tests)
open ShiftEnclosure (packedEntry)

noncomputable section

attribute [local irreducible] Region.Mem ShiftEnclosure.referenceAt

/-- On an extended candidate, the model, weight, and target match the single
shift table that supplies the reference point evaluations. -/
theorem frozenFormBounded_of_extended (s : Layout n) (base : Certificate (CVec a) (Tests s))
    (view : TensorMap [CVec a] [ShiftEnclosure.Data (shiftLayout s)]) (w : (extend s base view).witness)
    (admitTest : ∀ xs : Tuple Tensor (Tests s), (∀ o : Coord [], 0 < xs.get .here o) →
      base.premise.Mem (baseData s w.val) xs)
    (shiftPass : ∀ x, (ShiftEnclosure.certificate (shiftLayout s)).premise.Mem (shiftData s view w.val) x →
      (ShiftEnclosure.certificate (shiftLayout s)).conclusion.Mem (shiftData s view w.val) x)
    (d : ExtendedCertificateData (shiftLayout s).chart.parameters)
    (model : ∀ q ∈ d.params, d.model q = ShiftEnclosure.referenceAt (shiftLayout s) (shiftData s view w.val))
    (weight : d.weight = packedEntry (shiftData s view w.val) 0 ScalarField.weight.column)
    (target : d.modelFormBound = packedEntry (shiftData s view w.val) 0 ScalarField.modelFormBound.column) :
    FrozenFormBounded d (FrozenEnclosure.decodeNumbers (shiftLayout s) (frozenData s view w.val)) := by
  let chk := frozenWitness s base view w admitTest
  have shared : FrozenEnclosure.shiftPrefix (shiftLayout s) chk.val = shiftData s view w.val :=
    frozen_shiftPrefix s view w.val
  refine FrozenEnclosure.frozenFormBounded_of_witness (shiftLayout s) chk ?_ d ?_ ?_ ?_
  · simpa only [shared] using shiftPass
  · simpa only [shared] using model
  · simpa only [shared] using weight
  · simpa only [shared] using target

/-- Assign the common reference model and its target before the base decoder
installs the pressure, adjoints, profiles and row data. -/
def withModel (s : Layout n) (v : Tensor (ShiftEnclosure.Data (shiftLayout s)))
    (D : CellLayerData (shiftLayout s).chart.parameters C nE nM) :
    CellLayerData (shiftLayout s).chart.parameters C nE nM :=
  {D with cert := {D.cert with
    model := fun _ => ShiftEnclosure.referenceAt (shiftLayout s) v
    modelFormBound := packedEntry v 0 ScalarField.modelFormBound.column}}

end
end AlpogeBuckmaster.Translation.FrozenEnclosureCandidate
