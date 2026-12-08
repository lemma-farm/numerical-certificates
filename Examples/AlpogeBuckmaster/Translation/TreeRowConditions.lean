import Translation.TreeRowConditionsGlobal
import Translation.AssemblyBlindness

namespace AlpogeBuckmaster.Translation.TreeRowConditions
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Assembly CellCalculus Matrix
open TreeGauge (EntriesVanish productValue productValue_at adjointValue adjointValue_at)
open AssemblyElimination (finiteHeadUnit finiteHeadUnit_eq)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

/-- The row metadata selects from the tree's own rows. Port indices beyond
the named keys use the specified default. -/
structure RowLayout (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s) where
  rank : (K : Fin D.mesh.count) → CellVar D.mesh K (R.layouts K) → ℕ
  reason : (K : Fin D.mesh.count) → (a : CellVar D.mesh K (R.layouts K)) →
    RowReason (TreeCandidate.decode s d) K a
  kappa : Fin k → Fin s.slaved
  zeta : Fin k → Fin s.free
  portDefault : Fin s.free
  ports : List (ℕ × Fin s.free × Option (Fin s.free) × Bool)

private def RowLayout.port {s : TreeCandidate.Layout R} {d : TreeCandidate.Tables s}
    (l : RowLayout s d) (j : ℕ) : Fin s.free × Option (Fin s.free) × Bool :=
  ((l.ports.find? (fun a => a.1 == j)).map Prod.snd).getD (l.portDefault,none,false)

/-- The slaved row coefficients are read directly from the tree embedding. -/
def decodeRows (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s) (l : RowLayout s d) :
    RowEntry D R (TreeCandidate.decode s d) where
  rowVars _ _ := (Finset.univ : Finset (Fin s.slaved))
  rowCoef K a i := d.embedding (pairCoord (s.embeddingRow ⟨K,.inl (.inl a)⟩)
    (finSumFinEquiv (.inl i)))
  rank := l.rank
  reason := l.reason
  kappa := l.kappa
  zeta := l.zeta
  portRe j := (l.port j).1
  portIm j := (l.port j).2.1
  portConj j := (l.port j).2.2

variable (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s) (l : RowLayout s d)

private def embeddingDifference : Tensor (CMat s.embeddingRows s.width) :=
  fun o =>
    let a := s.embeddingRow.symm (o 0)
    d.embedding o - (decodeRows s d l).rowEmbed a.1 a.2 (finSumFinEquiv.symm (o 1))

private theorem embedding_of_check (pass : EntriesVanish (embeddingDifference s d l)) :
    ∀ K, (TreeCandidate.decode s d).embed K = (decodeRows s d l).rowEmbed K := by
  intro K
  funext a j
  change Fin s.slaved ⊕ Fin s.free at j
  have h := pass.at (s.embeddingRow ⟨K,a⟩) (finSumFinEquiv j)
  change d.embedding (pairCoord (s.embeddingRow ⟨K,a⟩) (finSumFinEquiv j)) -
    (decodeRows s d l).rowEmbed (s.embeddingRow.symm (s.embeddingRow ⟨K,a⟩)).1
      (s.embeddingRow.symm (s.embeddingRow ⟨K,a⟩)).2 (finSumFinEquiv.symm (finSumFinEquiv j)) = 0 at h
  have hj : (finSumFinEquiv : Fin s.slaved ⊕ Fin s.free ≃ Fin s.width).symm (finSumFinEquiv j) = j :=
    finSumFinEquiv.symm_apply_apply j
  rw [s.embeddingRow.symm_apply_apply,hj] at h
  exact sub_eq_zero.mp h

private def cellTable (K : Fin D.mesh.count) : Tensor (CMat (s.rows K) (s.rows K)) :=
  fun o => R.cellForm K ((s.cellRow K).symm (o 0)) ((s.cellRow K).symm (o 1))

private def creditHead (j : Fin R.creditCount) : Tensor (CMat (R.creditPatch j).dataCount 1) :=
  fun o =>
    let K := R.creditOwner j (o 0)
    let a := R.creditCoord j (o 0)
    finiteHeadUnit (R := R) K a.1.1 (.inl (.inl a))

/-- Pressure heads use the same decoded coordinate axes and cell matrices as the signed tree. -/
structure HeadChecks : Prop where
  kernel : ∀ K, EntriesVanish (productValue (cellTable s K)
    (AssemblyBlindness.headTable D R K (s.cellRow K) (Fintype.equivFin (D.mesh.resolved K))))
  adjoint : ∀ K, EntriesVanish (productValue (adjointValue (cellTable s K))
    (AssemblyBlindness.headTable D R K (s.cellRow K) (Fintype.equivFin (D.mesh.resolved K))))
  credit : ∀ j, EntriesVanish (creditHead (R := R) j)

variable {s}

theorem HeadChecks.credit_zero (h : HeadChecks s)
    (valid : ∀ K, IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K)) :
    ∀ j e (ι : ℤ × ℤ), headUnit D R (R.creditOwner j e) ι (.inl (.inl (R.creditCoord j e))) = 0 := by
  intro j e ι
  let K := R.creditOwner j e
  let a := R.creditCoord j e
  by_cases eq : a.1.1 = ι
  · subst ι
    have checked := (h.credit j).at e (0 : Fin 1)
    change finiteHeadUnit (R := R) K a.1.1 (.inl (.inl a)) = 0 at checked
    rwa [finiteHeadUnit_eq K a.1.1 (valid K)] at checked
  · change (if a.1.1 = ι then presUnitMoment ((R.layouts K).layout a.1.1) a.2 else 0) = 0
    rw [ite_eq_right eq]

theorem HeadChecks.kernels (h : HeadChecks s)
    (valid : ∀ K, IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K)) :
    ∀ K (ι : D.mesh.resolved K),
      R.cellForm K *ᵥ headUnit D R K ι.1 = 0 ∧ (R.cellForm K)ᴴ *ᵥ headUnit D R K ι.1 = 0 := by
  intro K ι
  let e := s.cellRow K
  let f := Fintype.equivFin (D.mesh.resolved K)
  have H : ∀ b : CellVars D R K,
      AssemblyBlindness.headTable D R K e f (pairCoord (e b) (f ι)) = headUnit D R K ι.1 b := by
    intro b
    change finiteHeadUnit (R := R) K (f.symm (f ι)).1 (e.symm (e b)) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,finiteHeadUnit_eq K _ (valid K)]
  have cell (p q : CellVars D R K) :
      cellTable s K (pairCoord (e p) (e q)) = R.cellForm K p q := by
    change R.cellForm K (e.symm (e p)) (e.symm (e q)) = _
    rw [e.symm_apply_apply,e.symm_apply_apply]
  constructor
  · funext a
    have checked := (h.kernel K).at (e a) (f ι)
    rw [productValue_at, ← e.sum_comp] at checked
    change (∑ b : CellVars D R K, cellTable s K (pairCoord (e a) (e b)) *
      AssemblyBlindness.headTable D R K e f (pairCoord (e b) (f ι))) = 0 at checked
    simp only [H,cell] at checked
    change (∑ b, R.cellForm K a b * headUnit D R K ι.1 b) = 0
    exact checked
  · funext a
    have checked := (h.adjoint K).at (e a) (f ι)
    rw [productValue_at, ← e.sum_comp] at checked
    change (∑ b : CellVars D R K, adjointValue (cellTable s K) (pairCoord (e a) (e b)) *
      AssemblyBlindness.headTable D R K e f (pairCoord (e b) (f ι))) = 0 at checked
    simp only [H,adjointValue_at,cell] at checked
    change (∑ b, star (R.cellForm K b a) * headUnit D R K ι.1 b) = 0
    exact checked

variable (s)

structure Checks (e : ℝ) : Prop where
  embedding : EntriesVanish (embeddingDifference s d l)
  keyOrder : s.keyLayout.order = D.azimuthOrder
  head : HeadChecks s
  global : GlobalPasses d.global (fun i => finSumFinEquiv (.inl (l.kappa i)))
    (fun i => finSumFinEquiv (.inr (l.zeta i))) D.coercivity D.cert.multiplierWeight D.pinWeight e
  free : EntriesVanish (fun o : Coord [s.slaved,s.free] => (d.freeMap o : ℂ))
  kappa : ∀ i, (s.evalCell (l.kappa i)).isNone = true ∧ s.evalKappa (l.kappa i) = some i

set_option maxHeartbeats 650000 in
/-- Assemble the row conditions on the decoded tree, including its canonical
zero admissible tuple, using the finite row-reason replay on the same rows. -/
theorem of_checks {e : ℝ} (pass : Checks s d l e)
    (valid : ∀ K, IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K))
    (reasons : ∀ K a, (decodeRows s d l).Accounted K a) :
    Assembly.TreeRowConditions D R e (TreeCandidate.decode s d) (decodeRows s d l) where
  embed_eq := embedding_of_check s d l pass.embedding
  key_order := pass.keyOrder
  head_credit := pass.head.credit_zero valid
  justified := reasons
  global_eq := global_eq s d (decodeRows s d l) e pass.global
  freeMap_zero := by
    funext i j
    change Fin s.slaved at i
    change Fin s.free at j
    have h := pass.free.at i j
    change d.freeMap (pairCoord i j) = 0
    simpa only [Complex.ofReal_re,Complex.zero_re] using congrArg Complex.re h
  kappa_eval := fun i => ⟨Option.isNone_iff_eq_none.mp (pass.kappa i).1,(pass.kappa i).2⟩
  head_kernel := pass.head.kernels valid
  base_zero := fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end AlpogeBuckmaster.Translation.TreeRowConditions
