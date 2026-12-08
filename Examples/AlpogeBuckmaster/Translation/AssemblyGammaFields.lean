import Translation.AssemblyGammaProfiles

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open Matrix
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

def weightColumn (K : Fin D.mesh.count) : Weight k → CellVars D R K :=
  fun g => .inr g

def weightMap (K : Fin D.mesh.count) : Matrix (Weight k) (CellVars D R K) ℂ := by
  classical
  exact fun g v => if v = weightColumn K g then (match g with | .inl _ => 1 | .inr _ => 2) else 0

theorem weightMap_value (K : Fin D.mesh.count) (x : CellVars D R K → ℂ) :
    weightMap K *ᵥ x = pairWeightOf x := by
  classical
  funext g
  unfold weightMap mulVec dotProduct
  simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases g <;> simp [weightColumn, pairWeightOf]

/-- Pull back a family of polynomial columns along a matrix. -/
def pullback {U V : Type} [Fintype U] (M : Matrix U V ℂ) (F : U → Poly) (v : V) : Poly :=
  ∑ u, MvPolynomial.C (M u v) * F u

theorem polyLinear_pullback {U V : Type} [Fintype U] [Fintype V]
    (M : Matrix U V ℂ) (F : U → Poly) (x : V → ℂ) :
    polyLinear (pullback M F) x = polyLinear F (M *ᵥ x) := by
  unfold polyLinear pullback mulVec dotProduct
  simp_rw [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

def lowGradPoly (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (c : Grad)
    (v : CellVars D R K) : Poly := by
  classical
  let L := (R.layouts K).layout ι.1
  exact ∑ n : L.modes, ∑ j : Fin (L.degCoef+1), ∑ l : Fin (L.degCoef+1),
    if v = .inl (.inl ⟨ι, CellDatum.lowStrain n c.1 c.2 j l⟩) then fromBasis L.bases j l else 0

theorem lowGradPoly_value (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (c : Grad)
    (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    atPoint p (polyLinear (lowGradPoly K ι c) x) = lowGrad D R K ι x p c.1 c.2 := by
  classical
  rw [polyLinear_at]
  unfold lowGradPoly lowGrad lowStrainOf restrictData
  simp only [map_sum, apply_ite, map_zero, fromBasis_at, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp [Finset.sum_ite_eq']

/-- The band uses half of the pairing source in its nine gradient slots. -/
def Profiles.source (P : Profiles D degree) (K : Fin D.mesh.count) (ι : Label)
    (v : CellVars D R K) (j : Fin 12) : Poly :=
  if h : j.val < 9 then
    MvPolynomial.C (1 / 2 : ℂ) * pullback (weightMap K)
      (fun g => P.poly K ι g (⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩)) v
  else 0

theorem Profiles.source_at (P : Profiles D degree) (K : Fin D.mesh.count)
    (ι : Label) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    (fun j => atPoint p (polyLinear (fun v => P.source K ι v j) x)) =
      pairVec (fun a b => (1 / 2 : ℂ) * atPoint p (polyLinear
        (fun g => P.poly K ι g (a,b)) (pairWeightOf x))) 0 := by
  funext j
  unfold Profiles.source pairVec
  split_ifs with h
  · have e : polyLinear (fun v => MvPolynomial.C (1 / 2 : ℂ) *
        pullback (weightMap K) (fun g => P.poly K ι g (⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩)) v) x =
      MvPolynomial.C (1 / 2 : ℂ) * polyLinear (pullback (weightMap K)
        (fun g => P.poly K ι g (⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩))) x := by
      simp_rw [polyLinear, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [e, polyLinear_pullback, weightMap_value, map_mul]
    simp [atPoint]
  · simp [polyLinear]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
