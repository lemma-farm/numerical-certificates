import Translation.AssemblyGammaFields
import Translation.AssemblyPotentialPort

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellAnalysis (pairVec)
open Breakdown.CellCert.CellFormula (CellDatum)
open AssemblyGamma Matrix
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

/-- The velocity slots read the same native variables and tensor-product bases
as the paper's low-velocity field. -/
def lowVelPoly (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (a : Fin 3)
    (v : CellVars D R K) : Poly := by
  classical
  let L := (R.layouts K).layout ι.1
  exact ∑ n : L.modes, ∑ j : Fin L.degCoef, ∑ l : Fin L.degCoef,
    if v = .inl (.inl ⟨ι, CellDatum.lowVelocity n a j l⟩) then fromBasis L.bases j l else 0

theorem lowVelPoly_value (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (a : Fin 3)
    (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    atPoint p (polyLinear (lowVelPoly K ι a) x) = lowVel D R K ι x p a := by
  classical
  rw [polyLinear_at]
  unfold lowVelPoly lowVel lowVelocityOf restrictData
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

/-- The twelve profile slots assemble the nine gradient and three velocity
polynomial rows on the actual cell variable ordering. -/
def lowProfilePoly (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    Matrix (Fin 12) (CellVars D R K) Poly :=
  fun j => if h : j.val < 9 then
    lowGradPoly K ι (⟨j.val / 3, by omega⟩, ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩)
  else lowVelPoly K ι ⟨j.val - 9, by omega⟩

theorem lowProfilePoly_value (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (j : Fin 12)
    (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    atPoint p (polyLinear (lowProfilePoly K ι j) x) = lowProfile D R K ι x p j := by
  unfold lowProfilePoly lowProfile pairVec
  split_ifs
  · exact lowGradPoly_value K ι _ x p
  · exact lowVelPoly_value K ι _ x p

def upperProfilePoly (P : CouplingEntries D R) (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    Matrix (Fin 12) (CellVars D R K) Poly :=
  fun j => pullback (1 - (P.potential K).bandProjection) (lowProfilePoly K ι j)

def bandProfilePoly (P : CouplingEntries D R) (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    Matrix (Fin 12) (CellVars D R K) Poly :=
  fun j => pullback (P.potential K).bandProjection (lowProfilePoly K ι j)

theorem upperProfilePoly_value (P : CouplingEntries D R) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (j : Fin 12) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    atPoint p (polyLinear (upperProfilePoly P K ι j) x) =
      lowProfile D R K ι (upperPart D R K (P.potential K) x) p j := by
  classical
  rw [upperProfilePoly, polyLinear_pullback, lowProfilePoly_value, Matrix.sub_mulVec,
    Matrix.one_mulVec, upperPart]

theorem bandProfilePoly_value (P : CouplingEntries D R) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (j : Fin 12) (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    atPoint p (polyLinear (bandProfilePoly P K ι j) x) =
      lowProfile D R K ι (bandPart D R K (P.potential K) x) p j := by
  rw [bandProfilePoly, polyLinear_pullback, lowProfilePoly_value, bandPart]

end
end AlpogeBuckmaster.Translation.AssemblyPotential
