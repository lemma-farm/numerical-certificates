import Translation.AssemblyPotentialCover
import Translation.InstanceDataModel

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Assembly CellCalculus
open AssemblyRows (WeakMargins)
open Matrix

noncomputable section

abbrev ProfileVector := Fin 12 → ℂ
abbrev ProfileBilin := ProfileVector →ₗ[ℂ] ProfileVector →ₗ[ℂ] ℂ

private def velocity (i : Fin 3) : ProfileVector →ₗ[ℂ] ℂ :=
  LinearMap.proj ⟨9 + i.val, by omega⟩

private def gradient (i j : Fin 3) : ProfileVector →ₗ[ℂ] ℂ :=
  LinearMap.proj ⟨3 * i.val + j.val, by omega⟩

private def curl (i : Fin 3) : ProfileVector →ₗ[ℂ] ℂ :=
  ∑ j : Fin 3, ∑ l : Fin 3, (alternatingSymbol i j l : ℂ) • gradient l j

private theorem curl_apply (u : ProfileVector) (i : Fin 3) :
    curl i u = curlOfGrad (gradOf u) i := by
  simp [curl, curlOfGrad, gradient, gradOf]

private def product (f g : ProfileVector →ₗ[ℂ] ℂ) : ProfileBilin :=
  LinearMap.mk₂ ℂ (fun u v => f u * g v)
    (fun _ _ _ => by rw [map_add, add_mul])
    (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by rw [map_add, mul_add])
    (fun _ _ _ => by simp [mul_left_comm])

private theorem product_apply (f g : ProfileVector →ₗ[ℂ] ℂ) (u v : ProfileVector) :
    product f g u v = f u * g v := rfl

private def modelBilinMap (S G : Fin 3 → Fin 3 → ℂ) : ProfileBilin :=
  -(∑ i : Fin 3, ∑ j : Fin 3, product (curl i) (S i j • curl j)) +
    (∑ j : Fin 3, product (∑ l : Fin 3, G j l • velocity l) (curl j)) +
    (1 / 2 : ℂ) • ∑ i : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
      product (((alternatingSymbol i l n : ℂ) * G j l) • gradient i j) (velocity n)

private theorem modelBilinMap_apply (S G : Fin 3 → Fin 3 → ℂ) (u v : ProfileVector) :
    modelBilinMap S G u v = modelBilin S G (velOf u) (gradOf u) (velOf v) (gradOf v) := by
  simp only [modelBilinMap, modelBilin, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, product_apply, curl_apply, velocity, gradient, LinearMap.proj_apply,
    velOf, gradOf, smul_eq_mul, mul_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private def modelTripleMap (S G : Fin 3 → Fin 3 → ℂ) : ProfileBilin :=
  (1 / 2 : ℂ) • (modelBilinMap S G + (modelBilinMap S G).flip)

private theorem modelTripleMap_apply (S G : Fin 3 → Fin 3 → ℂ) (u v : ProfileVector) :
    modelTripleMap S G u v = modelTriple S G (velOf u) (gradOf u) (velOf v) (gradOf v) := by
  simp only [modelTripleMap, modelTriple, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.flip_apply, modelBilinMap_apply, smul_eq_mul]
  ring

private def basis (i : Fin 12) : ProfileVector := Pi.single i 1

private theorem basis_sum (v : ProfileVector) : (∑ i, v i • basis i) = v := by
  funext i
  simp [basis, Pi.single_apply, mul_ite]

def couplingMatrix (S G : Fin 3 → Fin 3 → ℂ) : Matrix (Fin 12) (Fin 12) ℂ :=
  fun i j => modelTripleMap S G (basis j) (basis i)

theorem couplingMatrix_eval (S G : Fin 3 → Fin 3 → ℂ) (u v : ProfileVector) :
    sesq12 (couplingMatrix S G) u v =
      modelTriple S G (velOf v) (gradOf v) (star (velOf u)) (star (gradOf u)) := by
  have target :
      modelTripleMap S G v (star u) =
        modelTriple S G (velOf v) (gradOf v) (star (velOf u)) (star (gradOf u)) :=
    modelTripleMap_apply S G v (star u)
  rw [← target]
  conv_rhs =>
    arg 1
    rw [← basis_sum v]
  conv_rhs =>
    arg 2
    rw [← basis_sum (star u)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Pi.star_apply, sesq12, couplingMatrix]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change star (u i) * modelTripleMap S G (basis j) (basis i) * v j = _
  ring

/-- The cell polynomial is extended to the whole plane for the source map.
On the cell it is the corresponding coefficient of the paper's reflected field. -/
def couplingAt (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (α : ℤ × ℤ)
    (p : ℝ × ℝ) : Matrix (Fin 12) (Fin 12) ℂ :=
  couplingMatrix (fun a b => (D.model.strain.comp K α a b).eval (D.mesh.box K) p)
    (fun a b => (D.model.vorticityGrad.comp K α a b).eval (D.mesh.box K) p)

theorem couplingAt_on_cell {D : CellLayerData k C nE nM} (K : Fin D.mesh.count)
    (α : ℤ × ℤ) (p : ℝ × ℝ) (h : 0 ≤ p.2) :
    couplingAt D K α p =
      couplingMatrix (fun a b => D.model.strain.planeValue D.mesh.box K α a b p)
        (fun a b => D.model.vorticityGrad.planeValue D.mesh.box K α a b p) := by
  simp [couplingAt, CellMatField.planeValue, labelValueAt, h]

def withCoupling (D : CellLayerData k C nE nM) {R : CellCalculusEntry D}
    (P : CouplingEntries D R) : CouplingEntries D R :=
  {P with potential := fun K => {P.potential K with couplingModel := couplingAt D K}}

theorem couplingAt_zero {D : CellLayerData k C nE nM} (K : Fin D.mesh.count) (α : ℤ × ℤ)
    (p : ℝ × ℝ) (h : 0 ≤ p.2)
    (S : ∀ a b, D.model.strain.planeValue D.mesh.box K α a b p = 0)
    (G : ∀ a b, D.model.vorticityGrad.planeValue D.mesh.box K α a b p = 0) :
    couplingAt D K α p = 0 := by
  rw [couplingAt_on_cell K α p h]
  ext i j
  simp [couplingMatrix, modelTripleMap_apply, modelTriple, modelBilin, S, G]

end
end AlpogeBuckmaster.Translation.AssemblyPotential
