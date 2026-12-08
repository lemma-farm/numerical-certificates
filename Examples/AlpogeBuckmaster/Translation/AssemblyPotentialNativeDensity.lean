import Translation.AssemblyPotentialNativeDensityColumns
import Translation.AssemblyPotentialNativeProfileChecks
import Translation.AssemblyPotentialNativeMoments

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Assembly CellCalculus Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellFormula (quadFormValue)
open NumericalCertificates AssemblyCellBlocks AssemblyGamma AssemblyElimination Matrix
open MvPolynomial (C X)
open private atMatrix from Translation.AssemblyPotentialKept
noncomputable section

variable {D : CellLayerData k U e m} {R : CellCalculusEntry D} {T : TreeEntry D R}

/-- Coefficient matrices for the eight terms of the kept potential. All
columns use the same cell variables as the finite elimination. -/
def keptColumns (Q : CouplingEntries D R)
    (localPart : ∀ K, D.mesh.resolved K → Matrix (Fin 12) (Fin 12) Poly) : KeptPolys Q :=
  fun K term =>
    let q := Q.potential K
    let upper := upperProfilePoly Q K
    let band := bandProfilePoly Q K
    let box := D.mesh.box K
    let β : ℝ := 3 / (2 * Real.sqrt 2)
    polynomialScale (match term with | .absorb _ => AssemblyGamma.lineWeight box | _ => X 0)
      (match term with
      | .upper ι ι' => polynomialSesq (upper ι) (couplingPoly D K (ι.val - ι'.val)) (upper ι')
      | .mixed ι ι' => polynomialSesq (upper ι) (couplingPoly D K (ι.val - ι'.val)) (band ι')
      | .localPart ι => polynomialSesq (band ι) (localPart K ι) (band ι)
      | .absorb ι => splitColumns ((R.leaves K).curlAbsorb ι.val) ((R.leaves K).strainAbsorb ι.val)
          ((R.leaves K).velocityAbsorb ι.val) (band ι)
      | .group i ι => splitColumns (q.groupStrain i) (q.groupKappa i / 2 * q.groupGrad i * q.length)
          (q.groupKappa i / 2 * q.groupGrad i / q.length) (upper ι)
      | .error ι => splitColumns (2 * q.epsStrain) (β * q.epsGrad * (q.epsLength + q.length))
          (2 * β * q.epsGrad / q.epsLength) (upper ι)
      | .long ι => polynomialScale (C (longFactor q ι.val : ℂ))
          (splitColumns (2 * q.longStrain) (β * q.longGrad * (q.epsLength + q.length))
            (2 * β * q.longGrad / q.epsLength) (upper ι))
      | .high ι => splitColumns (q.youngCurl * q.highStrain) (β * q.highGrad * q.youngStrain)
          (β * q.highGrad * q.youngVel) (upper ι))

private theorem upperColumns_value (Q : CouplingEntries D R) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    evaluateMatrix (upperProfilePoly Q K ι) p *ᵥ x =
      lowProfile D R K ι (upperPart D R K (Q.potential K) x) p := by
  funext j
  rw [← upperProfilePoly_value Q K ι j x p, polyLinear_at]
  exact Finset.sum_congr rfl fun d _ => mul_comm _ _

private theorem bandColumns_value (Q : CouplingEntries D R) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    evaluateMatrix (bandProfilePoly Q K ι) p *ᵥ x =
      lowProfile D R K ι (bandPart D R K (Q.potential K) x) p := by
  funext j
  rw [← bandProfilePoly_value Q K ι j x p, polyLinear_at]
  exact Finset.sum_congr rfl fun d _ => mul_comm _ _

private theorem profileCharges (c g v : ℝ) (G : Fin 3 → Fin 3 → ℂ) (u : Fin 3 → ℂ) :
    splitCharge c g v (velOf (pairVec G u)) (gradOf (pairVec G u)) =
      splitCharge c g v u (pairArray G) := by
  rw [velOf_pairVec,gradOf_pairVec]

private theorem profileCharges_eq (c g v : ℝ) (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    splitCharge c g v (velOf (lowProfile D R K ι x p)) (gradOf (lowProfile D R K ι x p)) =
      splitCharge c g v (lowVel D R K ι x p) (pairArray (lowGrad D R K ι x p)) :=
  profileCharges c g v _ _

private theorem absorb_eq (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    splitCharge ((R.leaves K).curlAbsorb ι.val) ((R.leaves K).strainAbsorb ι.val)
      ((R.leaves K).velocityAbsorb ι.val) (lowVel D R K ι x p)
      (pairArray (lowGrad D R K ι x p)) = absorbValue D R K ι x p := by
  simp only [splitCharge,cnormSq_curlOfGrad,cnormSq_pairArray,absorbValue]
  rfl

private theorem high_eq {V : Type} (q : PotentialData V) (G : Fin 3 → Fin 3 → ℂ)
    (u : Fin 3 → ℂ) :
    splitCharge (q.youngCurl * q.highStrain) (3 / (2 * Real.sqrt 2) * q.highGrad * q.youngStrain)
      (3 / (2 * Real.sqrt 2) * q.highGrad * q.youngVel) u (pairArray G) =
      highOwnCharge q (pairVec G u) := by
  have hG : strainOfVec (pairVec G u) = G := by
    funext a b
    exact congrFun (gradOf_pairVec G u) (a,b)
  simp only [highOwnCharge,hG,splitCharge,cnormSq_curlOfGrad,cnormSq_pairArray,velOf_pairVec]
  change _ + _ + _ = _ + _ * (_ + _)
  unfold cnormSq vecSq
  ring

private theorem atRadius (p : ℝ × ℝ) : atPoint p (X 0) = (p.1 : ℂ) := by
  simp [atPoint]

private theorem atLineWeight (box : CellBox) (p : ℝ × ℝ) :
    atPoint p (AssemblyGamma.lineWeight box) = (box.lineWeight p.1 : ℂ) := by
  by_cases h : box.r₁ = 0 <;> simp [AssemblyGamma.lineWeight, CellBox.lineWeight, h, atRadius]

theorem keptColumns_value (Q : CouplingEntries D R) (canon : Canonical Q)
    (localPart : ∀ K, D.mesh.resolved K → Matrix (Fin 12) (Fin 12) Poly)
    (local_value : ∀ K ι p, p ∈ (D.mesh.box K).rect →
      evaluateMatrix (localPart K ι) p = (R.leaves K).localMatrix ι.val p)
    (K : Fin D.mesh.count) (term : KeptTerm Q K) (x : CellVars D R K → ℂ)
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
    quadFormValue (evaluateMatrix (keptColumns Q localPart K term) p) x = density K term x p := by
  have hCoupling (α : ℤ × ℤ) :
      evaluateMatrix (couplingPoly D K α) p = (Q.potential K).couplingModel α p := by
    ext i j
    exact (couplingPoly_at D K α p i j).trans (congrFun₂ (canon.coupling K α p).symm i j)
  cases term with
  | upper ι ι' =>
    simp only [keptColumns, density]
    rw [polynomialScale_value _ _ _ _ _ (atRadius p),polynomialSesq_value,hCoupling,
      upperColumns_value,upperColumns_value,sesq12_dot]
  | mixed ι ι' =>
    simp only [keptColumns,density]
    rw [polynomialScale_value _ _ _ _ _ (atRadius p),polynomialSesq_value,hCoupling,
      upperColumns_value,bandColumns_value,sesq12_dot]
  | localPart ι =>
    simp only [keptColumns,density]
    rw [polynomialScale_value _ _ _ _ _ (atRadius p),polynomialSesq_value,local_value _ _ _ hp,
      bandColumns_value,← sesq12_dot]
    rfl
  | absorb ι =>
    simp only [keptColumns,density]
    rw [polynomialScale_value _ _ _ _ _ (atLineWeight _ p),splitColumns_value,bandColumns_value]
    rw [profileCharges_eq,absorb_eq]
  | group i ι =>
    simp only [keptColumns,density]
    rw [polynomialScale_value _ _ _ _ _ (atRadius p),splitColumns_value,upperColumns_value]
    rw [profileCharges_eq,groupCharge]
  | error ι =>
    simp only [keptColumns,density]
    rw [polynomialScale_value _ _ _ _ _ (atRadius p),splitColumns_value,upperColumns_value]
    rw [profileCharges_eq,epsOwnCharge]
  | long ι =>
    simp only [keptColumns,density]
    rw [polynomialScale_value _ _ _ _ _ (atRadius p),
      polynomialScale_value _ _ _ _ _ (MvPolynomial.eval_C _),splitColumns_value,upperColumns_value]
    rw [profileCharges_eq,longOwnCharge]
  | high ι =>
    simp only [keptColumns,density]
    rw [polynomialScale_value _ _ _ _ _ (atRadius p),splitColumns_value,upperColumns_value]
    rw [profileCharges_eq,high_eq]
    rfl

theorem keptChecks_of_coefficients {Q : CouplingEntries D R} (canon : Canonical Q)
    (localPart : ∀ K, D.mesh.resolved K → Matrix (Fin 12) (Fin 12) Poly)
    (local_value : ∀ K ι p, p ∈ (D.mesh.box K).rect →
      evaluateMatrix (localPart K ι) p = (R.leaves K).localMatrix ι.val p)
    {S : ∀ K : Fin D.mesh.count, (CellVars D R K → ℂ) → Prop} (raw : KeptPolys Q)
    (tests : ∀ K term i j, CoefficientChecks (keptColumns Q localPart K term i j) (raw K term i j)) :
    KeptChecks Q S raw := by
  intro K term x _ p hp
  have eq : keptColumns Q localPart K term = raw K term :=
    Matrix.ext fun i j => coefficientChecks_iff.mp (tests K term i j)
  have exact := keptColumns_value Q canon localPart local_value K term x p hp
  rw [eq] at exact
  change quadFormValue (atMatrix (raw K term) p) x = _ at exact
  rw [← exact]
  exact weakMargins_of_nonneg (fun _ => by simp)

end
end AlpogeBuckmaster.Translation.AssemblyPotential
