import Auxiliary.AssemblyEliminationChecks
import Translation.AssemblyEliminationTop

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open Assembly CellCalculus
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

/-- Budget test and aggregate curl, strain and velocity residuals for one
resolved mode. The floors and degrees in this table are the paper's data. -/
def tailMargins (K : Fin D.mesh.count) (B : CellBlocks (CellVars D R K))
    (ι : D.mesh.resolved K) : Fin 5 → ℝ :=
  let b := B.budget ι.1
  let box := D.mesh.box K
  let Q := ((R.layouts K).layout ι.1).degCoef
  let az := (|labelAzimuth D.azimuthOrder ι.1| : ℝ)
  ![b.hessFloor * TailBand.hessTailGain box Q az -
      (b.gradCharge box Q az + b.gradPotential + b.gradLeak + b.globalLeak +
        b.velCharge / TailBand.velTailGain box Q),
    b.gradAbsorb + b.gradPotential + b.gradLeak + b.globalLeak - totalStrainCost B ι.1,
    B.potentialCurlCost ι.1,
    b.curlAbsorb - B.potentialCurlCost ι.1,
    b.velAbsorb + b.velPotential + b.velLeak - totalVelCost B ι.1]

def tailTable (K : Fin D.mesh.count) (B : CellBlocks (CellVars D R K))
    (ι : D.mesh.resolved K) : Tensor (Vec 5) :=
  fun o => tailMargins K B ι (o 0)

def canonicalTopBlock (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    Matrix (CellVars D R K) (CellVars D R K) ℂ := by
  classical
  exact if h : ι ∈ D.mesh.resolved K then topBlock K ⟨ι, h⟩ else 0

def canonicalTop (K : Fin D.mesh.count) (budget : ℤ × ℤ → TailBand.TailBudget) :
    Matrix (CellVars D R K) (CellVars D R K) ℂ :=
  ∑ ι ∈ D.mesh.resolved K, ((budget ι).velCharge : ℂ) • canonicalTopBlock K ι

/-- Install both top fields from the budgets already used by the assembly. -/
def withCanonicalTop (K : Fin D.mesh.count) (B : CellBlocks (CellVars D R K)) :
    CellBlocks (CellVars D R K) :=
  { B with topBlock := canonicalTopBlock K, top := canonicalTop K B.budget }

theorem canonicalTopBlock_value (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (x : CellVars D R K → ℂ) :
    Breakdown.CellCert.CellFormula.quadFormValue (canonicalTopBlock K ι.1) x = topValue D R K ι x := by
  simpa only [canonicalTopBlock, dite_eq_left ι.2] using topBlock_value K ι x

theorem canonicalTopBlock_pressure_zero (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (d : CellVar D.mesh K (R.layouts K))
    (h : isPressureDatum ((R.layouts K).layout d.1.1) d.2 = true)
    (j : CellVars D R K) :
    canonicalTopBlock K ι (Sum.inl (Sum.inl d)) j = 0 ∧
      canonicalTopBlock K ι j (Sum.inl (Sum.inl d)) = 0 := by
  classical
  by_cases hi : ι ∈ D.mesh.resolved K
  · simpa only [canonicalTopBlock, dite_eq_left hi] using topBlock_pressure_zero K ⟨ι,hi⟩ d h j
  · simp [canonicalTopBlock, hi]

theorem canonicalTop_pressure_zero (K : Fin D.mesh.count) (budget : ℤ × ℤ → TailBand.TailBudget)
    (d : CellVar D.mesh K (R.layouts K))
    (h : isPressureDatum ((R.layouts K).layout d.1.1) d.2 = true)
    (j : CellVars D R K) :
    canonicalTop K budget (Sum.inl (Sum.inl d)) j = 0 ∧
      canonicalTop K budget j (Sum.inl (Sum.inl d)) = 0 := by
  classical
  constructor <;> unfold canonicalTop <;> rw [Matrix.sum_apply] <;> apply Finset.sum_eq_zero
  · intro ι _
    simp [(canonicalTopBlock_pressure_zero K ι d h j).1]
  · intro ι _
    simp [(canonicalTopBlock_pressure_zero K ι d h j).2]

/-- Link the tested margins and the computed top matrix to the same assembly
used by the cell-layer conditions. -/
theorem tailConditions_of_checked (A : AssemblyEntry D R)
    (cell : CellCalculusConditions D R)
    (hess : ∀ K, ∀ ι ∈ D.mesh.resolved K, ((A.blocks K).budget ι).hessFloor = (R.leaves K).hessFloor ι)
    (curl : ∀ K, ∀ ι ∈ D.mesh.resolved K, ((A.blocks K).budget ι).curlGradFloor = (R.leaves K).curlHessFloor ι)
    (check : ∀ K (ι : D.mesh.resolved K) xs,
      (weakTable 5).premise.Mem (tailTable K (A.blocks K) ι) xs →
      (weakTable 5).conclusion.Mem (tailTable K (A.blocks K) ι) xs)
    (block : ∀ K, (A.blocks K).topBlock = canonicalTopBlock K)
    (top : ∀ K, (A.blocks K).top = canonicalTop K (A.blocks K).budget) :
    TailConditions D R A := by
  have margins (K) (ι : D.mesh.resolved K) (i : Fin 5) : 0 ≤ tailMargins K (A.blocks K) ι i :=
    weakTable_nonneg ⟨tailTable K (A.blocks K) ι, check K ι⟩ i
  refine ⟨cell, ?_, hess, curl, ?_, ?_, ?_, ?_⟩
  · intro K ι hι
    simpa [tailMargins, TailBand.TailBudget.Holds, sub_nonneg] using margins K ⟨ι,hι⟩ 0
  · intro K ι hι
    simpa [tailMargins, sub_nonneg] using margins K ⟨ι,hι⟩ 1
  · intro K ι hι
    exact ⟨by simpa [tailMargins] using margins K ⟨ι,hι⟩ 2,
      by simpa [tailMargins, sub_nonneg] using margins K ⟨ι,hι⟩ 3⟩
  · intro K ι hι
    simpa [tailMargins, sub_nonneg] using margins K ⟨ι,hι⟩ 4
  · intro K
    rw [top K, block K, canonicalTop]

end
end AlpogeBuckmaster.Translation.AssemblyElimination
