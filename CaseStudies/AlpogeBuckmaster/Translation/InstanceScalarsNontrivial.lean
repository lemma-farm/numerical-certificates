import Translation.InstanceScalars
import Translation.ReductionScalarsNontrivial

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation MeasureTheory
open InstanceData.Reduction (Layout parameters)
open private admits from Translation.InstanceScalars
open private nontrivial_of_aligned from Translation.ReductionScalarsNontrivial
noncomputable section

/-- Install the scalar columns before decoding all of the instance data and original reduction. -/
def decodedData (s : Layout n width c e m) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :=
  InstanceData.Reduction.decodedData s (instanceWitness s w).val reps
    (CertificateScalars.ambientData (shape s) (rawShape s w.val) D) count B

attribute [local irreducible] Region.Mem

private theorem scalar_aligned (s : Layout n width c e m) (w : (certificate s).witness) :
    (scalarWitness s w).val = rawShape s w.val :=
  shape_shared s w

private theorem root_aligned (s : Layout n width c e m) (w : (certificate s).witness) :
    ReductionScalars.baseShape s.base (rootWitness s w).val = rawShape s w.val :=
  (ReductionScalars.cellWitness_value s.base (rootWitness s w)).symm.trans (shape_shared s w)

theorem nontrivial (s : Layout n width c e m) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let d := (decodedData s w reps D count B).cert
    ∀ q ∈ d.params, 4 * d.sizeBound ^ 2 / d.weight <
      (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile q σ) y))).toReal := by
  let v := rawShape s w.val
  let t := (shape s).rowShift.shift
  let b := CertificateScalarsSecants.bounds w.val
  have pass := CertificateScalarsAssembly.secants (a := baseWidth s) (shape s) (shapeInput s)
    (InstanceData.Reduction.certificate s) w (admits s (instanceWitness s w).val)
  have h := nontrivial_of_aligned (shape s) (scalarWitness s w) v (scalar_aligned s w) b pass D
  let u := ReductionScalars.baseShape s.base (rootWitness s w).val
  have eq : u = v := root_aligned s w
  let d := (decodedData s w reps D count B).cert
  have par : d.params = (ShiftEnclosure.withParameters t (CertificateScalars.shiftTable (shape s) u) D.cert).params := by
    unfold ExtendedCertificateData.params
    rfl
  have wei : d.weight = CertificateScalars.value (shape s) u .weight := rfl
  have prof : d.profile = ShiftEnclosure.familyAt t (CertificateScalars.shiftTable (shape s) u) := rfl
  have size : d.sizeBound = CertificateScalars.value (shape s) v .sizeBound := rfl
  change ∀ q ∈ d.params, _ / d.weight < (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile q σ) y))).toReal
  rw [par, wei, prof, size, eq]
  exact h

end
end AlpogeBuckmaster.Translation.InstanceScalars
