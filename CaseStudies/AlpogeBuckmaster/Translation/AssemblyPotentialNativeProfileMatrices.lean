import Translation.AssemblyPotentialModel
import Translation.AssemblyGammaFields
import Translation.CellCalculusRecordPins

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open AssemblyGamma NumericalCertificates Matrix
noncomputable section

private def modelBilinPoly (S G : Fin 3 → Fin 3 → Poly) (u v : ProfileVector) : Poly :=
  -(∑ i : Fin 3, ∑ j : Fin 3, (curlOfGrad (gradOf u) i * curlOfGrad (gradOf v) j) • S i j) +
    (∑ j : Fin 3, ∑ l : Fin 3, (velOf u l * curlOfGrad (gradOf v) j) • G j l) +
    (1 / 2 : ℂ) • ∑ i : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
      ((alternatingSymbol i l n : ℂ) * gradOf u (i,j) * velOf v n) • G j l

private theorem modelBilinPoly_map (f : Poly →ₗ[ℂ] ℂ) (S G : Fin 3 → Fin 3 → Poly)
    (u v : ProfileVector) :
    f (modelBilinPoly S G u v) = modelBilin (fun a b => f (S a b)) (fun a b => f (G a b))
      (velOf u) (gradOf u) (velOf v) (gradOf v) := by
  simp only [modelBilinPoly, modelBilin, map_add, map_neg, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  have strain : (∑ i : Fin 3, ∑ j : Fin 3,
      (curlOfGrad (gradOf u) i * curlOfGrad (gradOf v) j) * f (S i j)) =
      ∑ i : Fin 3, ∑ j : Fin 3, curlOfGrad (gradOf u) i * f (S i j) * curlOfGrad (gradOf v) j := by
    apply Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
  have mixed : (∑ j : Fin 3, ∑ l : Fin 3, (velOf u l * curlOfGrad (gradOf v) j) * f (G j l)) =
      ∑ j : Fin 3, ∑ l : Fin 3, velOf u l * f (G j l) * curlOfGrad (gradOf v) j := by
    apply Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun l _ => mul_right_comm _ _ _
  have vort : (∑ i : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
      ((alternatingSymbol i l n : ℂ) * gradOf u (i,j) * velOf v n) * f (G j l)) =
      ∑ i : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
        (alternatingSymbol i l n : ℂ) * f (G j l) * gradOf u (i,j) * velOf v n := by
    apply Finset.sum_congr rfl fun i _ => ?_
    apply Finset.sum_congr rfl fun l _ => ?_
    apply Finset.sum_congr rfl fun n _ => ?_
    apply Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [strain, mixed, vort]

/-- Apply the paper's symmetrized model map to polynomial entries. Its scalar
weights are independent of the spatial exponents. -/
def couplingMatrixPoly (S G : Fin 3 → Fin 3 → Poly) : Matrix (Fin 12) (Fin 12) Poly :=
  fun i j =>
    let u : ProfileVector := Pi.single j 1
    let v : ProfileVector := Pi.single i 1
    (1 / 2 : ℂ) • (modelBilinPoly S G u v + modelBilinPoly S G v u)

open private modelTripleMap_apply basis from Translation.AssemblyPotentialModel in
private theorem couplingMatrixPoly_map (f : Poly →ₗ[ℂ] ℂ) (S G : Fin 3 → Fin 3 → Poly)
    (i j : Fin 12) : f (couplingMatrixPoly S G i j) =
      couplingMatrix (fun a b => f (S a b)) (fun a b => f (G a b)) i j := by
  simp only [couplingMatrixPoly, map_smul, map_add, modelBilinPoly_map, couplingMatrix,
    modelTripleMap_apply, basis, modelTriple, smul_eq_mul]
  ring

@[simp] theorem couplingMatrixPoly_coeff (S G : Fin 3 → Fin 3 → Poly)
    (a : Fin 2 →₀ ℕ) (i j : Fin 12) :
    (couplingMatrixPoly S G i j).coeff a =
      couplingMatrix (fun u v => (S u v).coeff a) (fun u v => (G u v).coeff a) i j :=
  couplingMatrixPoly_map (MvPolynomial.lcoeff ℂ a) S G i j

@[simp] theorem couplingMatrixPoly_at (S G : Fin 3 → Fin 3 → Poly) (p : ℝ × ℝ) (i j : Fin 12) :
    atPoint p (couplingMatrixPoly S G i j) =
      couplingMatrix (fun a b => atPoint p (S a b)) (fun a b => atPoint p (G a b)) i j :=
  couplingMatrixPoly_map (MvPolynomial.aeval ![(p.1 : ℂ),(p.2 : ℂ)]).toLinearMap S G i j

/-- Change the decoded model coefficients from the cell's reference coordinates
to physical monomials before applying the finite coupling map. -/
def couplingPoly (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (α : ℤ × ℤ) :
    Matrix (Fin 12) (Fin 12) Poly :=
  couplingMatrixPoly (fun a b => reference (D.mesh.box K) (D.model.strain.comp K α a b).coef)
    (fun a b => reference (D.mesh.box K) (D.model.vorticityGrad.comp K α a b).coef)

@[simp] theorem couplingPoly_at (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (α : ℤ × ℤ) (p : ℝ × ℝ) (i j : Fin 12) :
    atPoint p (couplingPoly D K α i j) = couplingAt D K α p i j := by
  simp only [couplingPoly, couplingMatrixPoly_at, reference_at, couplingAt]
  rfl

/-- Read the same coefficient tensor as the leaf decoder, allowing different
radial and height degrees. -/
def localCoefficientsPoly (a : Tensor (EnergyLeaf.LocalCoefficients dr dz)) :
    Matrix (Fin 12) (Fin 12) Poly :=
  fun i j => ∑ u : Fin (dr+1), ∑ v : Fin (dz+1),
    MvPolynomial.C (a (EnergyLeaf.localCoeffCoord i j u v)) * monomial u.val v.val

@[simp] theorem localCoefficientsPoly_at (a : Tensor (EnergyLeaf.LocalCoefficients dr dz))
    (p : ℝ × ℝ) (i j : Fin 12) :
    atPoint p (localCoefficientsPoly a i j) = EnergyLeaf.decodeLocalCoefficients a p i j := by
  simp only [localCoefficientsPoly, EnergyLeaf.decodeLocalCoefficients, map_sum, map_mul,
    monomial_at, show ∀ a : ℂ, atPoint p (MvPolynomial.C a) = a from fun _ => MvPolynomial.eval_C _,
    mul_assoc]

def localMatrixPoly (s : CellLeaf.Layout P n) (w : Tensor P) (K : Fin n) (ι : ℤ × ℤ) :
    Matrix (Fin 12) (Fin 12) Poly :=
  if h : ι ∈ (s.mesh.cells K).resolved then
    localCoefficientsPoly (CellLeaf.projected (s.field K ⟨ι,h⟩).coefficients w)
  else 0

@[simp] theorem localMatrixPoly_at (s : CellLeaf.Layout P n) (w : Tensor P) (K : Fin n)
    (ι : ℤ × ℤ) (p : ℝ × ℝ) (i j : Fin 12) :
    atPoint p (localMatrixPoly s w K ι i j) = (CellLeaf.decode s w K).localMatrix ι p i j := by
  by_cases h : ι ∈ (s.mesh.cells K).resolved
  · simp [localMatrixPoly, CellLeaf.decode, CellLeaf.localMatrix, h]
  · simp [localMatrixPoly, CellLeaf.decode, CellLeaf.localMatrix, h]

def nativeLocalMatrixPoly {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) : Matrix (Fin 12) (Fin 12) Poly :=
  localMatrixPoly l.leaf w (K.cast (congrArg CellMesh.count same).symm) ι

@[simp] theorem nativeLocalMatrixPoly_at {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) (p : ℝ × ℝ) (i j : Fin 12) :
    atPoint p (nativeLocalMatrixPoly l w D same K ι i j) =
      ((l.decodeWithPins w D same).leaves K).localMatrix ι p i j := by
  rw [nativeLocalMatrixPoly, localMatrixPoly_at]
  have eq := ((l.fields w D same).toPaper_at (l.withCharges w D same) same K).2.1
  change (CellLeaf.decode l.leaf w _).localMatrix ι p i j =
    (((l.fields w D same).toPaper (l.withCharges w D same) same).leaves K).localMatrix ι p i j
  rw [eq]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyPotential
