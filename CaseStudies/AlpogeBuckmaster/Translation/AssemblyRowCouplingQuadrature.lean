import Translation.AssemblyRowBand
import Translation.EnergyLeafBasis

namespace AlpogeBuckmaster.Translation.AssemblyRows

open Breakdown.CertCell Assembly CellCalculus Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellEnergy MeasureTheory Polynomial
open EnergyLeaf
open AssemblyElimination (ofCoeff)
noncomputable section

/-- Pair a reference-coordinate test with a separable physical polynomial.
The radial polynomial includes any radial measure factor. -/
def polynomialBasisPairing (box : CellBox) (radial height : Polynomial ℝ) (test : CellPoly) : ℂ :=
  ∑ i : Fin (test.deg + 1), ∑ j : Fin (test.deg + 1),
    starRingEnd ℂ (test.coef i j) *
      (rectMoment box (radial * refRPoly box ^ i.val) (height * refZPoly box ^ j.val) : ℂ)

theorem polynomialBasisPairing_eq (box : CellBox) (valid : IsCellBox box)
    (radial height : Polynomial ℝ) (test : CellPoly) :
    polynomialBasisPairing box radial height test =
      ∫ p in box.rect, (((radial.eval p.1 * height.eval p.2 : ℝ) : ℂ)) *
        starRingEnd ℂ (test.eval box p) := by
  let rr (i : Fin (test.deg + 1)) := radial * refRPoly box ^ i.val
  let zz (j : Fin (test.deg + 1)) := height * refZPoly box ^ j.val
  let g (i j : Fin (test.deg + 1)) (p : ℝ × ℝ) : ℂ :=
    starRingEnd ℂ (test.coef i j) * (( (rr i).eval p.1 * (zz j).eval p.2 : ℝ) : ℂ)
  have gc i j : Continuous (g i j) := by
    have hr := (rr i).continuous
    have hz := (zz j).continuous
    unfold g
    fun_prop
  have point (p : ℝ × ℝ) :
      (((radial.eval p.1 * height.eval p.2 : ℝ) : ℂ)) * starRingEnd ℂ (test.eval box p)
        = ∑ i, ∑ j, g i j p := by
    simp only [CellPoly.eval, map_sum, map_mul, map_pow, Complex.conj_ofReal,
      Finset.mul_sum, g, rr, zz, eval_mul, eval_pow, refRPoly_eval, refZPoly_eval, Complex.ofReal_mul,
      Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [show (fun p : ℝ × ℝ => (((radial.eval p.1 * height.eval p.2 : ℝ) : ℂ)) *
      starRingEnd ℂ (test.eval box p)) = fun p => ∑ i, ∑ j, g i j p from funext point]
  have integ {ι : Type} [Fintype ι] (F : ι → ℝ × ℝ → ℂ) (hc : ∀ i, Continuous (F i)) :
      (∫ p in box.rect, ∑ i, F i p) = ∑ i, ∫ p in box.rect, F i p :=
    integral_finsetSum _ fun i _ =>
      (hc i).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integ _ (fun i => continuous_finsetSum _ fun j _ => gc i j)]
  simp_rw [integ _ (gc _)]
  unfold polynomialBasisPairing
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [g]
  rw [integral_const_mul, integral_complex_ofReal, ← rectIntegral, rectIntegral_eval_mul valid]

private def strainSlot (a b : Fin 3) : Fin 12 :=
  ⟨3 * a.val + b.val, by omega⟩

private def velocitySlot (a : Fin 3) : Fin 12 :=
  ⟨9 + a.val, by omega⟩

private theorem pairVec_strainSlot (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ)
    (a b : Fin 3) : pairVec S V (strainSlot a b) = S a b := by
  have ha : (3 * a.val + b.val) / 3 = a.val := by omega
  have hb : (3 * a.val + b.val) % 3 = b.val := by omega
  have hs : 3 * a.val + b.val < 9 := by omega
  unfold pairVec strainSlot
  rw [dite_eq_left hs]
  congr

private theorem pairVec_velocitySlot (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ)
    (a : Fin 3) : pairVec S V (velocitySlot a) = V a := by
  have h : ¬ 9 + a.val < 9 := by omega
  unfold pairVec velocitySlot
  rw [dite_eq_right h]
  apply congrArg V
  apply Fin.ext
  change 9 + a.val - 9 = a.val
  omega

variable {D : CellLayerData k Param nE nM} {R : CellCalculusEntry D}
variable {A : AssemblyEntry D R} {degree : Fin D.mesh.count → ℕ}

/-- The two volume portions use the same cross-test coefficient tables as
the band and projected tail rows. All other columns vanish. -/
def finiteCouplingRowVector (degrees : CrossDegreeBounds A degree)
    (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount) (ι : D.mesh.resolved K)
    (basis : BasisTables count) : ((R.layouts K).layout ι.1).Datum → ℂ :=
  let entry (j l : ℕ) (c : Fin 12) :=
    polynomialBasisPairing (D.mesh.box K)
      (X * radialPoly basis.decode j) (heightPoly basis.decode l)
      (ofCoeff (rowCrossCoefficients degrees K i ι.1 (Finset.mem_union_right _ ι.2) c))
  Sum.elim (fun x => entry x.2.2.2.1 x.2.2.2.2 (strainSlot x.2.1 x.2.2.1))
    (Sum.elim (fun x => entry x.2.2.1 x.2.2.2 (velocitySlot x.2.1)) (fun _ => 0))

theorem finiteCouplingRowVector_eq (degrees : CrossDegreeBounds A degree) (mesh : IsCellMesh D.mesh)
    (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount) (ι : D.mesh.resolved K)
    (basis : BasisTables count)
    (layoutBox : ((R.layouts K).layout ι.1).box = D.mesh.box K)
    (basisMatches : basis.Matches ((R.layouts K).layout ι.1).bases)
    (basisDegree : ((R.layouts K).layout ι.1).degCoef < count) :
    finiteCouplingRowVector degrees K i ι basis =
      couplingRowVector ((R.layouts K).layout ι.1)
        (modelVelocity D K ((A.blocks K).rowLabel i - ι.1))
        (modelVorticity D K ((A.blocks K).rowLabel i - ι.1))
        (rowTestPoly D K (A.blocks K) i) := by
  let L := (R.layouts K).layout ι.1
  have entry (j l : ℕ) (hj : j < count) (hl : l < count) (c : Fin 12) :
      polynomialBasisPairing (D.mesh.box K)
        (X * radialPoly basis.decode j) (heightPoly basis.decode l)
        (ofCoeff (rowCrossCoefficients degrees K i ι.1 (Finset.mem_union_right _ ι.2) c)) =
      ∫ p in (D.mesh.box K).rect, (p.1 : ℂ) * basisValue L.bases j l p *
        starRingEnd ℂ (rowCrossTest D K (A.blocks K) i ι.1 p c) := by
    rw [polynomialBasisPairing_eq _ (mesh.box_valid K)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc :
      MeasurableSet ((D.mesh.box K).rect))] with p hp
    rw [AssemblyElimination.ofCoeff_eval, rowCrossCoefficients_eval degrees mesh K i ι.1 _ p hp,
      eval_mul, eval_X, BasisTables.radialPoly_eq basisMatches hj,
      BasisTables.heightPoly_eq basisMatches hl, radialPoly_eval, heightPoly_eval, basisValue]
    push_cast
    ring
  funext x
  rcases x with ⟨n, a, b, j, l⟩ | ⟨n, a, j, l⟩ | x
  · simp only [finiteCouplingRowVector, couplingRowVector, Sum.elim_inl]
    rw [entry j l (j.isLt.trans_le basisDegree) (l.isLt.trans_le basisDegree), couplingStrainRow, layoutBox]
    apply integral_congr_ae
    filter_upwards with p
    simp only [rowCrossTest, crossTest, pairVec_strainSlot,
      Complex.conj_conj, L]
  · simp only [finiteCouplingRowVector, couplingRowVector, Sum.elim_inr, Sum.elim_inl]
    rw [entry j l (j.isLt.trans basisDegree) (l.isLt.trans basisDegree), couplingVelocityRow, layoutBox]
    apply integral_congr_ae
    filter_upwards with p
    simp only [rowCrossTest, crossTest, pairVec_velocitySlot, Complex.conj_conj, L]
  · rfl

end
end AlpogeBuckmaster.Translation.AssemblyRows
