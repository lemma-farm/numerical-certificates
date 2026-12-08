import Translation.AssemblyCellLayerElimination
import Translation.AssemblyCellBlockPack

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks
open NumericalCertificates RealNode ComplexNode Matrix
open Breakdown.CertCell CellCalculus Assembly
open AssemblyElimination
open TreeGauge (EntriesVanish adjointValue adjointValue_at)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {K : Fin D.mesh.count}
variable {B : CellBlocks (CellVars D R K)}

private theorem hermitian_of_pass (a : Matrix (Fin n) (Fin n) ℂ)
    (pass : EntriesVanish (fun o => matrixTable (Equiv.refl _) a o -
      adjointValue (matrixTable (Equiv.refl _) a) o)) : a.IsHermitian := by
  apply Matrix.IsHermitian.ext_iff.mpr
  intro i j
  have h := pass.at i j
  rw [adjointValue_at] at h
  exact (sub_eq_zero.mp h).symm

/-- The coefficient test applies only at zero band slack. -/
def zeroErrorTable (t : EliminationTables K B) (ι : D.mesh.band K)
    (j : Fin 9) (u : Fin t.width) : Tensor (CMat (t.degree + 2) (t.degree + 2)) :=
  fun o => ((1 - B.bandSlack / B.bandSlack : ℝ) : ℂ) *
    ∑ v, t.range v u * t.fields.errorPoly (D.mesh.box K)
      (labelAzimuth D.azimuthOrder ι.val) ι.val (B.bandWeight ι.val (gradSlot j)) v j (o 0) (o 1)

/-- Apply the finite tests to the computed elimination matrices and coefficients. -/
structure ResidualChecks (t : EliminationTables K B) : Prop where
  residual : Passes (weakForm t.width)
    (matrixTable (Equiv.refl _) ((t.rangeᴴ * t.remainder * t.range).map fun a => (a.re : ℂ)))
  gradWeight : ∀ ι : D.mesh.band K, Passes (positiveTable 9) (fun o => B.bandWeight ι.val (gradSlot (o 0)))
  velWeight : ∀ ι : D.mesh.band K, Passes (weakTable 3) (fun o => B.bandWeight ι.val ⟨9 + (o 0).val, by
    have bound : (o 0).val < 3 := (o 0).isLt
    omega⟩)
  turns : ∀ ι : D.mesh.band K, labelAzimuth D.azimuthOrder ι.val ≠ 0 ∧ labelAzimuth D.azimuthOrder ι.val ^ 2 ≠ 1
  slack : Passes (weakTable 1) (fun _ => B.bandSlack)
  slackLt : Passes (positiveTable 1) (fun _ => 1 - B.bandSlack)
  zeroError : ∀ (ι : D.mesh.band K) j u, EntriesVanish (zeroErrorTable t ι j u)
  rowWeightSymm : EntriesVanish (fun o => matrixTable (Equiv.refl _) B.rowWeight o -
    adjointValue (matrixTable (Equiv.refl _) B.rowWeight) o)
  rowWeight : Passes (positiveForm B.rowCount) (matrixTable (Equiv.refl _) B.rowWeight)
  dominanceSymm : EntriesVanish (fun o => matrixTable (Equiv.refl _) t.rowDominance o -
    adjointValue (matrixTable (Equiv.refl _) t.rowDominance) o)
  dominance : Passes (weakForm B.rowCount) (matrixTable (Equiv.refl _) t.rowDominance)

theorem ResidualChecks.checked {t : EliminationTables K B} (h : ResidualChecks t) : t.Checked where
  residual := h.residual
  gradWeight ι hi := h.gradWeight ⟨ι, hi⟩
  velWeight ι hi := h.velWeight ⟨ι, hi⟩
  turns ι hi := h.turns ⟨ι, hi⟩
  slack := h.slack
  slackLt := h.slackLt
  zeroError zero ι hi j u := by
    funext a b
    have pass := (h.zeroError ⟨ι, hi⟩ j u).at a b
    simp only [zeroErrorTable, zero, zero_div, sub_zero, Complex.ofReal_one, one_mul] at pass
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
    exact pass
  rowWeightHermitian := hermitian_of_pass B.rowWeight h.rowWeightSymm
  rowWeight := h.rowWeight
  dominanceHermitian := hermitian_of_pass t.rowDominance h.dominanceSymm
  dominance := h.dominance

namespace Packed

/-- The factors certify the remainder of the same assembly row weights. -/
def weightFactorWidth (L : Axes D R) (rank : Fin D.mesh.count → ℕ) : ℕ :=
  ∑ K, rank K * (L.cell K).rows

def weightFactors (L : Axes D R) (rank : Fin D.mesh.count → ℕ)
    (view : TensorMap [P] [CVec (weightFactorWidth L rank)]) (w : Tensor P)
    (s : Seeds D R T) (tables : Tables L) :
    AssemblyRows.WeightFactors (decodeEntries L tables s).assembly rank :=
  fun K =>
    let offset := ∑ i ∈ Finset.Iio K, rank i * (L.cell i).rows
    ((view.pipeMaps (TreeCandidate.Packed.complexMatrix offset)).eval (.cons w .nil)).get .here

end Packed
end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks
