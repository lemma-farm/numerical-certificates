import Auxiliary.ShiftDomain
import Translation.ShiftGradients

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode MeasureTheory Breakdown
noncomputable section

attribute [local irreducible] Region.Mem certificate

/-- Install the finite parameter and frame fields in the authors' data type.
The remaining fields of d are supplied by other parts of the translation. -/
def withParameters (s : Layout) (w : Tensor (Data s)) (d : ExtendedCertificateData s.chart.parameters) :
    ExtendedCertificateData s.chart.parameters :=
  {d with adjointSet := adjoints s
          radius := fun i => packedEntry w (offRadius s) i.val
          scale := fun i => packedEntry w (offScale s) i.val
          stiffRadius := packedEntry w 0 ScalarField.stiffRadius.column
          stiffNorm := packedEntry w 0 ScalarField.stiffNorm.column
          frame := frameMatrix (Frame.decode (planes s w) 0)}

theorem frame_clauses (s : Layout) (w : (certificate s).witness) (d : ExtendedCertificateData s.chart.parameters) :
    let c := withParameters s w.val d
    IsUnit c.frame ∧ ∀ x : Fin s.chart.parameters → ℝ,
      (∑ j ∈ c.adjointSetᶜ, (∑ i, c.frame i j * x i)^2) ≤ c.stiffNorm^2 * ∑ i, x i^2 :=
  frame_bounds s w

/-- Evaluate the finite field tables at the parameter itself. -/
def differencesAt (s : Layout) (w : Tensor (Data s)) (q : Fin s.chart.parameters → ℝ)
    (σ : ℝ) (y : Space3) : Tuple Tensor [Vec 3,Vec 3] :=
  (differences s).eval (.cons w (.cons (fun u => q (u 0)) (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))

def boxAt (s : Layout) (w : Tensor (Data s)) (q : Fin s.chart.parameters → ℝ)
    (σ : ℝ) (y : Space3) : Space3 :=
  WithLp.toLp 2 (fun i => ((differencesAt s w q σ y).get (.next .here)) (vecCoord i))

/-- One seed realizes an admissible parameter for the entire spacetime field. -/
theorem box_seed (s : Layout) (w : (certificate s).witness) (q : Fin s.chart.parameters → ℝ)
    (hq : q ∈ Parameters.domain (adjoints s) (fun i => packedEntry w.val (offRadius s) i.val)
      (fun i => packedEntry w.val (offScale s) i.val) (packedEntry w.val 0 ScalarField.stiffRadius.column)) :
    ∃ z, ∀ σ, boxDifference s w.val z σ = boxAt s w.val q σ := by
  rw [← range_projectSeed s w] at hq
  obtain ⟨z,hz⟩ := hq
  let seed : Tensor (Vec s.chart.parameters) := fun u => z (u 0)
  let p := ((projectSeed s).eval (.cons w.val (.cons seed .nil))).get .here
  have hp : p = fun u => q (u 0) := by
    funext u
    have same : vecCoord (u 0) = u := by funext a; exact Fin.cases rfl (fun b => Fin.elim0 b) a
    exact (congrArg p same).symm.trans (congrFun hz (u 0))
  refine ⟨seed,fun σ => ?_⟩
  funext y
  let value (t : Tensor (Vec s.chart.parameters)) : Space3 :=
    let v := (differences s).eval (.cons w.val (.cons t (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))
    WithLp.toLp 2 (fun i => (v.get (.next .here)) (vecCoord i))
  change value p = value (fun u => q (u 0))
  rw [hp]

/-- For each parameter in the decoded box and weighted ball, both the uniform
bound and the cubic gradient integral follow from the same finite tables. -/
theorem box_bounds_at (s : Layout) (w : (certificate s).witness) (d : ExtendedCertificateData s.chart.parameters)
    (q : Fin s.chart.parameters → ℝ) (hq : q ∈ (withParameters s w.val d).params)
    (σ : ℝ) :
    (∀ y, ‖boxAt s w.val q σ y‖ ≤ (decodeShift s w.val).boxSup) ∧
      (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (boxAt s w.val q σ) y‖^3)) ≤ ENNReal.ofReal ((decodeShift s w.val).boxGrad^3) := by
  obtain ⟨z,hz⟩ := box_seed s w q hq
  rw [← hz σ]
  have hb := bounds_of_shift_witness s w.val w.property z σ
  exact ⟨hb.2.1, (mesh_gradient_bounds s w.val (mesh_of_witness s w.val w.property)).2 _ hb.2.2.2⟩

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
