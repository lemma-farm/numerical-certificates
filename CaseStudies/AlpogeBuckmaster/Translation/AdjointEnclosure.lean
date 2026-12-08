import Auxiliary.AdjointEnclosureRows
import Auxiliary.AdjointEnclosureQuadratic
import Translation.AdjointBounds

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape CertReduction MeasureTheory
noncomputable section

attribute [local irreducible] Region.Mem

theorem isAdjointShapeEntry_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (count s) C nE nM) (countEq : D.mesh.count = n) (F : GivenShapeEntry (count s)) :
    CellReduction.Instantiation.IsAdjointShapeEntry (decodedData s w.val reps D countEq F)
      (AdjointCandidate.decodeAdjoint s.base (baseData s w.val)) := by
  have shape := AdjointCandidate.isAdjointShapeEntry_of_witness regularity s.base (baseWitness s w) reps D countEq F
  exact ⟨shape.params_valid, shape.azimuth_eq, shape.field_valid, shape.highOrder_ge, shape.adjoint_eq⟩

/-- The appended table proves the paper's full adjoint quadratic condition
on the same data that carries the checked adjoint shape. The only field
identification used here is the common shape evaluator correspondence. -/
theorem adjointQuadraticBounded_of_witness
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (count s) C nE nM) (countEq : D.mesh.count = n) (F : GivenShapeEntry (count s)) :
    AdjointQuadraticBounded (decodedData s w.val reps D countEq F).cert (quadraticNumbers s w.val) := by
  apply (Adjoint.adjointQuadraticBounded_iff _ _).2
  constructor
  · intro ε he
    have pass := (extra_checks s w ε 0 0 he).1
    unfold quadraticCheck Region.Mem at pass
    rwa [TensorMap.pipeMaps_eval,TensorMap.pipeMaps_eval,sample_eval,
      quadraticArgs_eval s w.val reps D countEq F 0 0 ε] at pass
  · intro i hi q _ σ
    have active : i ∈ AdjointShape.activeSet (adjoints s) := hi
    let W := AdjointCandidate.adjointWitness s.base (baseWitness s w)
    let field := AdjointShape.fieldWitness (adjoints s) W i active
    exact (adjoint_bounds_of_witness s w i active (agree _ _ field) σ).1

/-- The same candidate certifies the separate L² integral and its nonnegative bound
for every active adjoint, including rows with a cubic quadratic-form coefficient. -/
theorem adjoint_l2
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (count s) C nE nM) (countEq : D.mesh.count = n) (F : GivenShapeEntry (count s)) :
    let d := (decodedData s w.val reps D countEq F).cert
    (∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ σ,
      (∫⁻ y, ENNReal.ofReal (‖d.adjoint j q σ y‖ ^ 2)) ≤ ENNReal.ofReal (d.adjointL2 j ^ 2)) ∧
    (∀ j ∈ d.adjointSet, 0 ≤ d.adjointL2 j) := by
  intro d
  let W := AdjointCandidate.adjointWitness s.base (baseWitness s w)
  have bounds (i : Fin (count s)) (hi : i ∈ d.adjointSet) (σ : ℝ) :=
    let field := AdjointShape.fieldWitness (adjoints s) W i hi
    (adjoint_bounds_of_witness s w i hi (agree _ _ field) σ).2
  exact ⟨fun j hj _ _ σ => (bounds j hj σ).1, fun j hj => (bounds j hj 0).2⟩

end
end AlpogeBuckmaster.Translation.AdjointEnclosure
