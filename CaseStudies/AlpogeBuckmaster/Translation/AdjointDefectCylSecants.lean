import Translation.PotentialCylEval
import Translation.AdjointDefectSecantSamples

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.PotentialShape Breakdown.AdjointDefect
open PotentialEvaluation (cylindricalField cylindricalField_eval)
open ShiftEnclosure (vectorTensor)
open private tuple_one from Translation.PotentialCylEval
noncomputable section

set_option maxHeartbeats 1200000

theorem cylindricalField_tuple_eval (s : PotentialCyl.Layout P) (w : (PotentialCyl.certificate s).witness)
    (m : ℕ) (σ : ℝ) (y : Space) :
    (cylindricalField s m).eval (fieldPoint w.val σ y) =
      .cons (vectorTensor (cylField m (PotentialCyl.decode s w.val) σ y)) .nil := by
  rw [tuple_one ((cylindricalField s m).eval _)]
  congr 1
  funext u
  have eta : vecCoord (u 0) = u := by
    funext j
    exact Fin.cases rfl (fun k => Fin.elim0 k) j
  exact (congrArg (((cylindricalField s m).eval (fieldPoint w.val σ y)).get .here) eta.symm).trans
    (cylindricalField_eval s w m σ y (u 0))

attribute [local irreducible] pointLipschitz pointSecantMargin cylindricalField

/-- Common two-point checks on the decoded cylindrical vector potential
supply the Lipschitz premise used by the pin matrix secant proof. -/
theorem cylindrical_lipschitz_of_checks (s : PotentialCyl.Layout P) (w : (PotentialCyl.certificate s).witness)
    (m : ℕ) (σ : ℝ) (L : NNReal)
    (pass : ∀ x y ε, 0 < ε → 0 < ((pointLipschitz (cylindricalField s m)).eval (pairArgs w.val σ x y L ε)).get
      .here (fun i => Fin.elim0 i)) :
    LipschitzWith L (cylField m (PotentialCyl.decode s w.val) σ) :=
  lipschitzWith_of_packed_checks (cylindricalField s m) w.val σ _ L (cylindricalField_tuple_eval s w m σ) pass

/-- The installed cylindrical pin potentials need no spatial-derivative
evaluator. The packed secants and two-point tests compare them to the
independent packed pin matrices on the same candidate. -/
theorem pin_round_of_packed_bound (s : PotentialEntry.Layout P n k)
    (w : (PotentialEntry.certificate s).witness) (m : ℕ)
    (d : ExtendedCertificateData k) (r : AdjointDefectEntry k)
    (predicted : Fin k → TensorMap [P,R0,Vec 3] [Mat 3 3])
    (pin : ∀ l σ y, (predicted l).eval (fieldPoint w.val σ y) = .cons (matrixTensor (d.pin l σ y)) .nil)
    (L : Fin k → NNReal) (cap : Fin k → ℝ → Space → ℝ)
    (energy : periodLIntegral (fun σ y => ∑ l, cap l σ y) ≤ ENNReal.ofReal (r.pinRound^2))
    (lipPass : ∀ l σ x y ε, 0 < ε → 0 <
      ((pointLipschitz (cylindricalField (PotentialEntry.cylindrical s l) m)).eval
        (pairArgs w.val σ x y (L l) ε)).get .here (fun i => Fin.elim0 i))
    (secantPass : ∀ l σ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, 0 <
      ((pointSecantMargin (cylindricalField (PotentialEntry.cylindrical s l) m) (predicted l)).eval
        (marginArgs w.val σ y h (cap l σ y) ε)).get .here (fun i => Fin.elim0 i)) :
    let r' := {r with pins := (PotentialEntry.decodePinShape s w.val m).pinData}
    ∀ c : Fin k → ℝ,
      periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r'.pins.potential l σ) y))) ≤
        ENNReal.ofReal (r'.pinRound ^ 2 * ∑ l, c l ^ 2) := by
  intro r'
  refine pin_round_of_lipschitz_secant_bound d r' cap L ?_ energy ?_
  · intro l σ
    exact cylindrical_lipschitz_of_checks _ (PotentialEntry.cylindricalWitness s w l) m σ (L l)
      (lipPass l σ)
  · intro l σ y h hh ε he
    have pass := secantPass l σ y h hh ε he
    rw [pointSecantMargin_eval (cylindricalField (PotentialEntry.cylindrical s l) m) (predicted l) w.val σ
      (r'.pins.potential l σ) (d.pin l σ y) y h (cap l σ y) ε
      (cylindricalField_tuple_eval _ (PotentialEntry.cylindricalWitness s w l) m σ) (pin l σ y)] at pass
    exact pass

theorem pin_round_of_packed_checks (s : PotentialEntry.Layout P n k)
    (w : (PotentialEntry.certificate s).witness) (m : ℕ)
    (d : ExtendedCertificateData k) (r : AdjointDefectEntry k)
    (predicted : Fin k → TensorMap [P,R0,Vec 3] [Mat 3 3])
    (pin : ∀ l σ y, (predicted l).eval (fieldPoint w.val σ y) = .cons (matrixTensor (d.pin l σ y)) .nil)
    (L : Fin k → NNReal) (cap : Fin k → ℝ → Space → ℝ)
    (energy : EnergyChecks w.val shells (Set.univ : Set (Fin k → ℝ))
      (fun _ σ y => ∑ l, cap l σ y) r.pinRound)
    (lipPass : ∀ l σ x y ε, 0 < ε → 0 <
      ((pointLipschitz (cylindricalField (PotentialEntry.cylindrical s l) m)).eval
        (pairArgs w.val σ x y (L l) ε)).get .here (fun i => Fin.elim0 i))
    (secantPass : ∀ l σ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0, 0 <
      ((pointSecantMargin (cylindricalField (PotentialEntry.cylindrical s l) m) (predicted l)).eval
        (marginArgs w.val σ y h (cap l σ y) ε)).get .here (fun i => Fin.elim0 i)) :
    let r' := {r with pins := (PotentialEntry.decodePinShape s w.val m).pinData}
    ∀ c : Fin k → ℝ,
      periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r'.pins.potential l σ) y))) ≤
        ENNReal.ofReal (r'.pinRound ^ 2 * ∑ l, c l ^ 2) :=
  pin_round_of_packed_bound s w m d r predicted pin L cap energy.bound_const lipPass secantPass

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
