import Translation.PotentialScalarEval
import Translation.AdjointDefectCylSecants

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect
open ShiftEnclosure (vectorTensor)
open private tuple_one from Translation.PotentialCylEval
noncomputable section

set_option maxHeartbeats 1200000

/-- The two potential value programs read the same series and chart that
`PotentialEntry.withPotentials` installs in the adjoint defect rows. -/
def thetaField (s : PotentialEntry.Layout P n k) (j : Fin k) :
    TensorMap [P,R0,Vec 3] [Vec 3] :=
  PotentialEvaluation.vectorPotential (s.seriesChart j) (s.series j) PotentialSeries.KeyLayout.theta

def phiField (s : PotentialEntry.Layout P n k) (j : Fin k) :
    TensorMap [P,R0,Vec 3] [Vec 3] :=
  PotentialEvaluation.vectorPotential (s.seriesChart j) (s.series j) PotentialSeries.KeyLayout.phi

private theorem to_vector_tuple (x : Space) (t : Tuple Tensor [Vec 3])
    (h : ∀ i, t.get .here (vecCoord i) = x i) : t = .cons (vectorTensor x) .nil := by
  rw [tuple_one t]
  congr 1
  funext u
  have eta : vecCoord (u 0) = u := by
    funext a
    exact Fin.cases rfl (fun b => Fin.elim0 b) a
  exact (congrArg (t.get .here) eta.symm).trans (h (u 0))

theorem thetaField_eval (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (azimuth : ℕ) (j : Fin k) (hj : j ∈ s.active) (σ : ℝ) (y : Space) :
    (thetaField s j).eval (fieldPoint w.val σ y) =
      .cons (vectorTensor ((((PotentialEntry.decode s w.val azimuth).series j).toPotentialData
        ((PotentialEntry.decode s w.val azimuth).params j)).theta σ y)) .nil := by
  apply to_vector_tuple
  exact PotentialEvaluation.theta_eval (s.seriesChart j) (s.series j) (PotentialEntry.seriesWitness s w j hj) σ y

theorem phiField_eval (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (azimuth : ℕ) (j : Fin k) (hj : j ∈ s.active) (σ : ℝ) (y : Space) :
    (phiField s j).eval (fieldPoint w.val σ y) =
      .cons (vectorTensor ((((PotentialEntry.decode s w.val azimuth).series j).toPotentialData
        ((PotentialEntry.decode s w.val azimuth).params j)).phi σ y)) .nil := by
  apply to_vector_tuple
  exact PotentialEvaluation.phi_eval (s.seriesChart j) (s.series j) (PotentialEntry.seriesWitness s w j hj) σ y

def zeroPrediction (P : TensorTy) : TensorMap [P,R0,Vec 3] [Mat 3 3] :=
  .bind (t := Mat 3 3) (∑ᵀ (i,j) over [] => 0) (.ret (.cons .here .nil))

attribute [local irreducible] thetaField phiField pointSecantMargin

/-- The paper's phi-gradient energy is bounded by raw point tests on the
installed phi field. The secant implication handles the totalized gradient
also when differentiability fails. -/
theorem phiGrad_le_of_packed_checks (s : PotentialEntry.Layout P n k)
    (w : (PotentialEntry.certificate s).witness) (azimuth : ℕ)
    (j : Fin k) (hj : j ∈ s.active) (σ : ℝ) (y : Space) (cap : ℝ)
    (pass : ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      0 < ((pointSecantMargin (phiField s j) (zeroPrediction P)).eval
          (marginArgs w.val σ y h cap ε)).get .here (fun i => Fin.elim0 i)) :
    let e := PotentialEntry.decode s w.val azimuth
    matSq (fderiv ℝ (((e.series j).toPotentialData (e.params j)).phi σ) y) ≤ cap := by
  intro e
  let F := ((e.series j).toPotentialData (e.params j)).phi σ
  apply matSq_fderiv_le_of_secants F y cap
  intro h hh ε he
  have test := pass h hh ε he
  have pred : (zeroPrediction P).eval (fieldPoint w.val σ y) = .cons (matrixTensor 0) .nil := by
    change Tuple.cons (F := Tensor) (a := Mat 3 3) (fun _ => 0) .nil = _
    congr 1
  rw [pointSecantMargin_eval (phiField s j) (zeroPrediction P) w.val σ F 0 y h cap ε
    (phiField_eval s w azimuth j hj σ) pred] at test
  exact test

private def forgetParameter (P : TensorTy) (k : ℕ) :
    TensorMap [P,Vec k,R0,Vec 3] [P,R0,Vec 3] :=
  tensorMap [w,_q,σ,y] => yieldTensors [w,σ,y]

/-- The theta amplitude itself can be the radial energy sample. No analytic
pointwise comparison is required of the witness. -/
def thetaEnergyLayout (s : PotentialEntry.Layout P n k) (j : Fin k)
    (layout : EnergyLayout P shells k) : EnergyLayout P shells k :=
  {layout with sample := (forgetParameter P k).pipeMaps (thetaField s j)}

def thetaEnergy (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (azimuth : ℕ) (j : Fin k) (hj : j ∈ s.active) (layout : EnergyLayout P shells k)
    (v : (energyCertificate (thetaEnergyLayout s j layout)).witness)
    (same : v.val = w.val)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w.val) i <
      vectorEntry (read layout.knots w.val) (i+1)) :
    let e := PotentialEntry.decode s w.val azimuth
    EnergyChecks w.val shells (Set.univ : Set (Fin k → ℝ)) (fun _ σ y =>
      ‖(((e.series j).toPotentialData (e.params j)).theta σ y)‖^2) (cap layout w.val) := by
  intro e
  refine ⟨thetaEnergyLayout s j layout, same ▸ v.property, origin, ordered, rfl, ?_⟩
  intro q _ σ _ y
  let θ := ((e.series j).toPotentialData (e.params j)).theta σ y
  have sample : sampleVector (thetaEnergyLayout s j layout) w.val q σ y = θ := by
    have ev : ((thetaEnergyLayout s j layout).sample.eval (sampleArgs w.val q σ y)) =
        .cons (vectorTensor θ) .nil := by
      simp only [thetaEnergyLayout, TensorMap.pipeMaps_eval]
      have inputs : (forgetParameter P k).eval (sampleArgs w.val q σ y) = fieldPoint w.val σ y := rfl
      rw [inputs]
      exact thetaField_eval s w azimuth j hj σ y
    unfold sampleVector
    rw [ev]
    rfl
  rw [sample]

/-- Packed radial heights and the finite displaced phi samples suffice for
the exact paper gradient energy. -/
def phiEnergy (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (azimuth : ℕ) (j : Fin k) (hj : j ∈ s.active) (layout : EnergyLayout P shells k)
    (v : (energyCertificate layout).witness) (same : v.val = w.val)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w.val) i <
      vectorEntry (read layout.knots w.val) (i+1))
    (pass : ∀ q σ, σ ∈ Set.Icc (0 : ℝ) 1 → ∀ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      0 < ((pointSecantMargin (phiField s j) (zeroPrediction P)).eval
          (marginArgs w.val σ y h (‖sampleVector layout w.val q σ y‖^2) ε)).get
          .here (fun i => Fin.elim0 i)) :
    let e := PotentialEntry.decode s w.val azimuth
    EnergyChecks w.val shells (Set.univ : Set (Fin k → ℝ)) (fun _ σ y =>
      matSq (fderiv ℝ (((e.series j).toPotentialData (e.params j)).phi σ) y)) (cap layout w.val) := by
  intro e
  refine ⟨layout, same ▸ v.property, origin, ordered, rfl, ?_⟩
  intro q _ σ hσ y
  exact phiGrad_le_of_packed_checks s w azimuth j hj σ y _ (pass q σ hσ y)


end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
