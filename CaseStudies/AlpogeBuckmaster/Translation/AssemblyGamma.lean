import Translation.AssemblyGammaMatrices
import Translation.AssemblyElimination
import Translation.AssemblyCellBlocks
import Certificate.AssemblyGammaTables

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open AssemblyElimination Matrix MeasureTheory
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}
variable {width : Fin D.mesh.count → ℕ}

private abbrev Passes (c : Certificate P Q) (w : Tensor P) : Prop :=
  ∀ xs, c.premise.Mem w xs → c.conclusion.Mem w xs

private def gramCoord (m : Fin modes) (i j : Fin (k+k)) : Coord [modes, k+k, k+k] :=
  Fin.cases m (Fin.cases i (Fin.cases j (fun r => Fin.elim0 r)))

/-- Decode the gamma data on the labels of the shared assembly block. -/
def decodeGamma (s : AssemblyCellBlocks.CellAxes)
    (w : GammaTable (Fintype.card s.modes) k) : PairingData k where
  gammaModes := s.modes.filter fun ι => s.lookup (fun i => w.active (vecCoord i)) ι ≠ 0
  gammaWeight := s.lookup (fun i => w.weight (vecCoord i))
  gammaGram ι i j := s.lookup (fun l => w.gram (gramCoord l (finSumFinEquiv i) (finSumFinEquiv j))) ι

def decodePairing (L : AssemblyCellBlocks.Axes D R)
    (t : ∀ K, GammaTable (Fintype.card (L.cell K).modes) k) :
    Fin D.mesh.count → PairingData k :=
  fun K => decodeGamma (L.cell K) (t K)

abbrev BandTables (A : AssemblyEntry D R) (d : Fin D.mesh.count → ℕ) :=
  ∀ K, BandFields (CellVars D R K) (A.blocks K).rowCount (d K)

private theorem source_value (A : AssemblyEntry D R) {fields : BandTables A d}
    (P : Profiles D degree) (K : Fin D.mesh.count) (ι : Label) (hi : ι ∈ D.mesh.band K)
    (link : (fields K).Matches (B := A.blocks K) (D.mesh.box K) (D.mesh.band K))
    (check : ∀ v j, reference (D.mesh.box K) ((fields K).pairing ι v j) = P.source K ι v j)
    (x : CellVars D R K → ℂ) (p : ℝ × ℝ) :
    linearField ((A.blocks K).pairingSource ι) x p =
      pairVec (fun a b => (1 / 2 : ℂ) * atPoint p (polyLinear
        (fun g => P.poly K ι g (a,b)) (pairWeightOf x))) 0 := by
  rw [← P.source_at K ι x p]
  funext j
  simp only [linearField, polyLinear_at, link.pairing ι hi]
  apply Finset.sum_congr rfl
  intro v _
  rw [← check v j, reference_at]

def realGramTable (A : Matrix (Weight k) (Weight k) ℂ) : Tensor (CMat (k+k) (k+k)) :=
  matrixTable finSumFinEquiv (A.map fun a => (a.re : ℂ))

private theorem realGram_nonneg (A : Matrix (Weight k) (Weight k) ℂ)
    (h : Passes (weakForm (k+k)) (realGramTable A)) (w : Weight k → ℝ) :
    0 ≤ quadFormValue A (fun i => (w i : ℂ)) := by
  rw [← form_real_input A w]
  exact matrix_nonneg finSumFinEquiv _ h _

def keptTable (P : Profiles D degree) (K : Fin D.mesh.count)
    (A : AssemblyEntry D R) (Q : PairingData k) (range : Matrix (CellVars D R K) (Fin cols) ℂ) :
    Tensor (CMat cols cols) :=
  matrixTable (Equiv.refl _)
    ((rangeᴴ * (P.keptMatrix K Q - (A.blocks K).pairingKept) * range).map fun a => (a.re : ℂ))

/-- All inequalities refer to the assembly's actual kept block, source
coefficients, and mode costs. The residual is tested on the supplied real
columns used by elimination. -/
structure Checks (A : AssemblyEntry D R) (Q : Fin D.mesh.count → PairingData k)
    (P : Profiles D degree) (pr : Projections R) (fields : BandTables A d)
    (columns : ∀ K, Matrix (CellVars D R K) (Fin (width K)) ℂ)
    (support : ∀ _ : Fin D.mesh.count, Finset Label) : Prop where
  kept : ∀ K, Passes (weakForm (width K)) (keptTable P K A (Q K) (columns K))
  source : ∀ K, ∀ ι ∈ D.mesh.band K, ∀ v j,
    reference (D.mesh.box K) ((fields K).pairing ι v j) = P.source K ι v j
  cover : ∀ K ι, ι ∈ P.labels → ι ∉ D.mesh.band K →
    ι ∈ (Q K).gammaModes ∨ ∀ g c, P.poly K ι g c = 0
  projection : ∀ K (ι : D.mesh.resolved K), ι.1 ∈ P.labels → ι.1 ∈ (Q K).gammaModes →
    P.NormalEquations pr K ι
  resolved : ∀ K (ι : D.mesh.resolved K), ι.1 ∈ P.labels → ι.1 ∈ (Q K).gammaModes →
    Passes (weakForm (k+k)) (realGramTable ((Q K).gammaGram ι.1 - P.gammaResolved pr K ι))
  resolvedCost : ∀ K (ι : D.mesh.resolved K), ι.1 ∈ P.labels → ι.1 ∈ (Q K).gammaModes →
    Passes (weakTable 1) (fun _ => (A.blocks K).pairingStrainCost ι.1 - (Q K).gammaWeight ι.1)
  otherSupport : ∀ K ι, ι ∈ P.labels → ι ∈ (Q K).gammaModes →
    ι ∉ D.mesh.resolved K → ι ∉ D.mesh.band K → ι ∈ (A.blocks K).leakModes
  other : ∀ K ι, ι ∈ P.labels → ι ∈ (Q K).gammaModes →
    ι ∉ D.mesh.resolved K → ι ∉ D.mesh.band K →
    Passes (weakForm (k+k)) (realGramTable ((Q K).gammaGram ι - P.gammaOther K ι))
  otherCost : ∀ K ι, ι ∈ P.labels → ι ∈ (Q K).gammaModes →
    ι ∉ D.mesh.resolved K → ι ∉ D.mesh.band K →
    Passes (weakTable 1) (fun _ => (A.blocks K).leakStrain ι - (Q K).gammaWeight ι)
  gammaPositive : ∀ K, ∀ ι ∈ (Q K).gammaModes,
    Passes (positiveTable 1) (fun _ => (Q K).gammaWeight ι)
  gammaNonneg : ∀ K, ∀ ι ∈ (Q K).gammaModes,
    Passes (weakForm (k+k)) (realGramTable ((Q K).gammaGram ι))
  leakNonneg : ∀ K, ∀ ι ∈ support K, Passes (weakTable 1) (fun _ => (A.blocks K).leakStrain ι)
  costNonneg : ∀ K, ∀ ι ∈ support K, Passes (weakTable 1) (fun _ => (A.blocks K).pairingStrainCost ι)

set_option maxHeartbeats 500000 in
theorem pairingConditions_of_checks (A : AssemblyEntry D R) (Q : Fin D.mesh.count → PairingData k)
    (P : Profiles D degree) (pr : Projections R) (fields : BandTables A d)
    (columns : ∀ K, Matrix (CellVars D R K) (Fin (width K)) ℂ)
    (support : Fin D.mesh.count → Finset Label)
    (S : ∀ K, (CellVars D R K → ℂ) → Prop)
    (mesh : IsCellMesh D.mesh) (cell : CellCalculusConditions D R)
    (hp : P.AEMatches R) (bandExact : P.ExactBand R)
    (link : ∀ K, (fields K).Matches (B := A.blocks K) (D.mesh.box K) (D.mesh.band K))
    (range : ∀ K x, S K x → ∃ z : Fin (width K) → ℝ, x = columns K *ᵥ (fun i => (z i : ℂ)))
    (costSupport : ∀ K ι, ι ∉ support K → (A.blocks K).leakStrain ι = 0 ∧
      (A.blocks K).pairingStrainCost ι = 0)
    (check : Checks A Q P pr fields columns support) : PairingConditions D R A Q S := by
  have positive K ι (hi : ι ∈ (Q K).gammaModes) : 0 < (Q K).gammaWeight ι :=
    positiveTable_pos ⟨_, check.gammaPositive K ι hi⟩ 0
  have active K ι (hi : ι ∈ P.labels) (hb : ι ∉ D.mesh.band K)
      (hn : ∃ g a b, ¬ (fun p => R.pairProfile K g ι p a b) =ᵐ[volume.restrict (D.mesh.box K).rect] 0) :
      ι ∈ (Q K).gammaModes := by
    rcases check.cover K ι hi hb with h | h
    · exact h
    · obtain ⟨g,a,b,hn⟩ := hn
      exfalso
      apply hn
      filter_upwards [hp.profiles K ι hi g a b] with p hp
      rw [← hp]
      simp [Profiles.decode, h g (a,b)]
  refine ⟨mesh, cell, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K x hx
    obtain ⟨z, hz⟩ := range K x hx
    let G : Matrix (Fin (width K)) (Fin (width K)) ℂ :=
      (columns K)ᴴ * (P.keptMatrix K (Q K) - (A.blocks K).pairingKept) * columns K
    have h : 0 ≤ quadFormValue (G.map fun a => (a.re : ℂ)) (fun i => (z i : ℂ)) :=
      matrix_nonneg (Equiv.refl _) (G.map fun a => (a.re : ℂ)) (check.kept K) _
    rw [form_real_input] at h
    unfold G at h
    rw [form_restrict, ← hz, form_sub, P.keptMatrix_value hp K (mesh.box_valid K)] at h
    exact sub_nonneg.mp h
  · intro K ι hi x _ p hι
    rw [source_value A (fields := fields) P K ι hi (link K) (check.source K ι hi)]
    have h : ι ∈ P.labels := by simpa only [hp.labels] using hι
    simp_rw [P.polyLinear_onBand bandExact K ι hi h]
  · intro K ι hi hι x _ p
    rw [source_value A (fields := fields) P K ι hi (link K) (check.source K ι hi)]
    have h : ι ∉ P.labels := by simpa only [hp.labels] using hι
    have zero (g : Weight k) (c : Grad) : P.poly K ι g c = 0 := by
      unfold Profiles.poly
      rw [dite_eq_right h]
    funext j
    unfold pairVec
    split_ifs
    · simp only [polyLinear, zero, mul_zero, Finset.sum_const_zero, map_zero, Pi.zero_apply]
    · rfl
  · intro K ι hr hl hn
    have hι : ι ∈ P.labels := by simpa only [hp.labels] using hl
    have hb : ι ∉ D.mesh.band K := fun b => (Finset.disjoint_left.mp (mesh.band_apart K) hr b)
    have ha := active K ι hι hb hn
    let i : D.mesh.resolved K := ⟨ι,hr⟩
    refine ⟨ha, positive K ι ha, sub_nonneg.mp (weakTable_nonneg ⟨_, check.resolvedCost K i hι ha⟩ 0), ?_⟩
    intro z
    have h := realGram_nonneg _ (check.resolved K i hι ha) z
    rw [form_sub, P.gammaResolved_value pr hp K (mesh.box_valid K) i hι (check.projection K i hι ha)] at h
    exact sub_nonneg.mp h
  · intro K ι hl hr hb hn
    have hι : ι ∈ P.labels := by simpa only [hp.labels] using hl
    have ha := active K ι hι hb hn
    refine ⟨ha, check.otherSupport K ι hι ha hr hb, positive K ι ha,
      sub_nonneg.mp (weakTable_nonneg ⟨_, check.otherCost K ι hι ha hr hb⟩ 0), ?_⟩
    intro z
    have h := realGram_nonneg _ (check.other K ι hι ha hr hb) z
    rw [form_sub, P.gammaOther_value hp K (mesh.box_valid K) ι hι] at h
    exact sub_nonneg.mp h
  · intro K ι hi
    exact ⟨positive K ι hi, realGram_nonneg _ (check.gammaNonneg K ι hi)⟩
  · intro K ι
    by_cases hi : ι ∈ support K
    · exact weakTable_nonneg ⟨_, check.leakNonneg K ι hi⟩ 0
    · rw [(costSupport K ι hi).1]
  · intro K ι
    by_cases hi : ι ∈ support K
    · exact weakTable_nonneg ⟨_, check.costNonneg K ι hi⟩ 0
    · rw [(costSupport K ι hi).2]

/-- Common cell-block and gamma decoders use the same mode enumeration and
zero extension for the mode costs. -/
theorem pairingConditions_of_decoded_checks
    (L : AssemblyCellBlocks.Axes D R) (w : AssemblyCellBlocks.Tables L)
    (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)
    (g : ∀ K, GammaTable (Fintype.card (L.cell K).modes) k)
    (P : Profiles D degree) (pr : Projections R)
    (columns : ∀ K, Matrix (CellVars D R K) (Fin (width K)) ℂ)
    (S : ∀ K, (CellVars D R K → ℂ) → Prop)
    (mesh : IsCellMesh D.mesh) (cell : CellCalculusConditions D R) (hp : P.AEMatches R) (bandExact : P.ExactBand R)
    (range : ∀ K x, S K x → ∃ z : Fin (width K) → ℝ, x = columns K *ᵥ (fun i => (z i : ℂ)))
    (check : Checks (AssemblyCellBlocks.decodeAssembly L w actuatorModel) (decodePairing L g) P pr
      (AssemblyCellBlocks.bandFields L w) columns (fun K => (L.cell K).modes)) :
    PairingConditions D R (AssemblyCellBlocks.decodeAssembly L w actuatorModel) (decodePairing L g) S := by
  refine pairingConditions_of_checks _ _ P pr _ columns _ S mesh cell hp bandExact
    (fun K => AssemblyCellBlocks.bandFields_matches L w actuatorModel K (D.mesh.band K)) range ?_ check
  intro K ι hι
  simp only [AssemblyCellBlocks.decodeAssembly, AssemblyCellBlocks.decodeBlocks,
    AssemblyCellBlocks.realColumn, AssemblyCellBlocks.CellAxes.lookup_of_not_mem _ _ _ hι, and_self]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
