import Translation.AssemblyPotentialNativeMomentKernel
import Certificate.AssemblyPotentialNativeMomentMatrix
import Translation.AssemblyPotentialNativeNormal
import Translation.AssemblyPotentialNativeMoments
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode PlaneJoins Matrix
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis CellCalculus Assembly
open AssemblyGamma MvPolynomial
open AssemblyElimination (matrixTable)
open TreeCandidate.Program (readTuple)
open private intMoment intMoment_eq gate_fin from Translation.AssemblyGammaNativeMoments
open private moment_sum moment_scale from Translation.AssemblyGammaPolynomials
open private wallArgs from Translation.AssemblyPotentialNativeNormal
open private momentMatrix from Translation.AssemblyPotentialKept
open private coeff4 read from Translation.AssemblyPotentialNativeMoments
noncomputable section

private theorem moment_physical (box : CellBox) (valid : IsCellBox box)
    (f : AssemblyElimination.Coeff d) :
    moment box (physical f) = ∑ a : Fin (d+1), ∑ b : Fin (d+1), f a b *
      ((EnergyLeaf.powerMoment box.r₁ box.r₂ a.val * EnergyLeaf.powerMoment box.z₁ box.z₂ b.val : ℝ) : ℂ) := by
  simp only [physical,moment_sum box valid,moment_scale box valid]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [moment_eq box valid]
  simp_rw [monomial_at]
  simpa only [Finset.sum_singleton, one_mul] using
    (EnergyLeaf.integral_rect_monomial_sum valid ({()} : Finset Unit)
      (fun _ => (1 : ℂ)) (fun _ => a.val) (fun _ => b.val))

theorem momentMatrixProgram_eval (f : Tensor (PolyColumns n n d)) (box : CellBox)
    (valid : IsCellBox box) :
    (momentMatrixProgram n d).eval (.cons f (wallArgs box)) =
      .cons (fun p => moment box (polynomialColumns f (p 0) (p 1))) .nil := by
  apply congrArg (fun q : Tensor (CMat n n) => Tuple.cons q .nil)
  funext p
  let i : Fin n := p 0
  let j : Fin n := p 1
  change (∑ u : Coord [n,n,d+1,d+1], ∑ _ : Coord [], ∑ _ : Coord [],
      ∑ _ : Coord [], ∑ _ : Coord [], f u *
      ((intMoment box.r₁ box.r₂ (u 2).val * intMoment box.z₁ box.z₂ (u 3).val : ℝ) : ℂ) *
      gate (k := .complex) i.val (u 0).val * gate (k := .complex) j.val (u 1).val) =
    moment box (polynomialColumns f i j)
  have unit (z : ℂ) : (∑ _ : Coord [], z) = z := by simp [Coord]
  simp_rw [unit,sum_coeffs]
  change (∑ u : Fin n, ∑ v : Fin n, ∑ a : Fin (d+1), ∑ b : Fin (d+1), f (coeffCoord u v a b) *
      ((intMoment box.r₁ box.r₂ a.val * intMoment box.z₁ box.z₂ b.val : ℝ) : ℂ) *
      gate (k := .complex) i.val u.val * gate (k := .complex) j.val v.val) = _
  rw [polynomialColumns,moment_physical box valid]
  simp only [gate_fin,intMoment_eq,mul_ite,mul_one,mul_zero,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

set_option maxHeartbeats 650000 in
theorem keptMomentMap_eval {D : CellLayerData k U e m} {R : CellCalculusEntry D}
    {L : AssemblyCellBlocks.Axes D R} {Q : CouplingEntries D R} (v : MomentViews P L Q)
    (w : Tensor P) (K : Fin D.mesh.count) (term : KeptTerm Q K)
    (walls : TensorMap [P] Walls) (valid : IsCellBox (D.mesh.box K))
    (wallEq : walls.eval (.cons w .nil) = wallArgs (D.mesh.box K)) :
    (keptMomentMap (v.kept K term) walls).eval (.cons w .nil) = .cons
      (matrixTable (L.var K) (momentMatrix (D.mesh.box K) (v.keptPolys w K term))) .nil := by
  unfold keptMomentMap
  rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,wallEq,readTuple (v.kept K term) w]
  simp only [Tuple.append]
  rw [momentMatrixProgram_eval _ _ valid]
  apply congrArg (fun q : Tensor (CMat (L.cell K).vars (L.cell K).vars) => Tuple.cons q .nil)
  have h (i j : Fin (L.cell K).vars) :
      polynomialColumns (TreeCandidate.Program.read (v.kept K term) w) i j =
        v.keptPolys w K term ((L.var K).symm i) ((L.var K).symm j) := by
    unfold MomentViews.keptPolys polynomialColumns
    simp only [Equiv.apply_symm_apply] <;> rfl
  funext p
  exact congrArg (moment (D.mesh.box K)) (h (p 0) (p 1))

end
end AlpogeBuckmaster.Translation.AssemblyPotential
