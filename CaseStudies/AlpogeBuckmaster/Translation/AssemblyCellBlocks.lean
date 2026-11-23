import Certificate.AssemblyCellBlockTables
import Translation.AssemblyEliminationFields
import Translation.AssemblyEliminationTail
import Translation.AssemblyRowTail
import Translation.AssemblyRowCrossBounded

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks
open NumericalCertificates RealNode Matrix
open ComplexNode (CMat)
open Breakdown.CertCell Breakdown.CertCell.Assembly
open Classical
noncomputable section

abbrev Label := ℤ × ℤ

structure CellAxes where
  vars : ℕ
  rows : ℕ
  modes : Finset Label
  modeIndex : modes ≃ Fin (Fintype.card modes)
  degree : ℕ
  tailDegree : ℕ

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- The variable equivalence can be the signed tree's cell row equivalence. -/
structure Axes (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D) where
  cell : Fin D.mesh.count → CellAxes
  var : ∀ K, CellVars D R K ≃ Fin (cell K).vars

abbrev CellAxes.Tables (s : CellAxes) :=
  CellTables s.vars s.rows (Fintype.card s.modes) s.degree s.tailDegree

abbrev Tables (L : Axes D R) := ∀ K, (L.cell K).Tables

private def coefficientCoord (l : Fin modes) (v : Fin vars) (c : Fin 12)
    (i j : Fin (d+1)) : Coord [modes, vars, 12, d+1, d+1] :=
  Fin.cases l (Fin.cases v (Fin.cases c (Fin.cases i (Fin.cases j (fun x => Fin.elim0 x)))))

/-- Zero extension uses the same label table for the coefficients, costs and flags. -/
def CellAxes.lookup (s : CellAxes) [Zero α] (f : Fin (Fintype.card s.modes) → α) (ι : Label) : α :=
  if h : ι ∈ s.modes then f (s.modeIndex ⟨ι, h⟩) else 0

theorem CellAxes.lookup_of_mem (s : CellAxes) [Zero α] (f : Fin (Fintype.card s.modes) → α)
    (ι : Label) (h : ι ∈ s.modes) :
    s.lookup f ι = f (s.modeIndex ⟨ι, h⟩) :=
  dite_eq_left h

theorem CellAxes.lookup_of_not_mem (s : CellAxes) [Zero α] (f : Fin (Fintype.card s.modes) → α)
    (ι : Label) (h : ι ∉ s.modes) : s.lookup f ι = 0 :=
  dite_eq_right h

def coefficients (s : CellAxes) {n d : ℕ}
    (w : Tensor ⟨.complex, [Fintype.card s.modes, n, 12, d+1, d+1]⟩)
    (ι : Label) (v : Fin n) (j : Fin 12) : AssemblyElimination.Coeff d :=
  s.lookup (fun l i k => w (coefficientCoord l v j i k)) ι

theorem coefficients_of_not_mem (s : CellAxes) {n d : ℕ}
    (w : Tensor ⟨.complex, [Fintype.card s.modes, n, 12, d+1, d+1]⟩)
    (ι : Label) (h : ι ∉ s.modes) (v : Fin n) (j : Fin 12) :
    coefficients s w ι v j = 0 := CellAxes.lookup_of_not_mem s _ ι h

def realColumn (s : CellAxes) (w : Tensor (Mat (Fintype.card s.modes) width))
    (j : Fin width) (ι : Label) : ℝ :=
  s.lookup (fun l => w (pairCoord l j)) ι

private def flagSet (s : CellAxes) (w : Tensor ⟨.int, [Fintype.card s.modes, 2]⟩) (j : Fin 2) :
    Finset Label :=
  s.modes.filter fun ι => s.lookup (fun l => w (pairCoord l j)) ι ≠ 0

def decodeSquare (e : V ≃ Fin n) (w : Tensor (CMat n n)) : Matrix V V ℂ :=
  fun i j => w (pairCoord (e i) (e j))

def bandFields (L : Axes D R) (w : Tables L) (K : Fin D.mesh.count) :
    AssemblyElimination.BandFields (CellVars D R K) (L.cell K).rows (L.cell K).degree where
  potential ι v j := coefficients (L.cell K) (w K).potentialSource ι (L.var K v) j
  pairing ι v j := coefficients (L.cell K) (w K).pairingSource ι (L.var K v) j
  map ι v j := coefficients (L.cell K) (w K).bandMap ι (L.var K v) j
  row i ι j := coefficients (L.cell K) (w K).rowBand ι i j

def tailPoly (L : Axes D R) (w : Tables L) (K : Fin D.mesh.count) (i : Fin (L.cell K).rows)
    (ι : Label) (j : Fin 12) : CellPoly :=
  AssemblyElimination.ofCoeff (coefficients (L.cell K) (w K).rowTail ι i j)

/-- Leaf floors are read from the same cell calculus as the signed tree. -/
def budget (L : Axes D R) (w : Tables L) (K : Fin D.mesh.count) (ι : Label) :
    Breakdown.CertCell.TailBand.TailBudget :=
  let b (j : Fin 8) := realColumn (L.cell K) (w K).tailBudget j ι
  { hessFloor := (R.leaves K).hessFloor ι
    curlGradFloor := (R.leaves K).curlHessFloor ι
    curlAbsorb := b 0
    gradAbsorb := b 1
    velAbsorb := b 2
    gradPotential := b 3
    velPotential := b 4
    gradLeak := b 5
    velLeak := b 6
    globalLeak := b 7 }

/-- The actuator model is supplied by the model layer. All other block fields
are read from the finite tables or computed from the cell calculus. -/
def decodeBlocks (L : Axes D R) (w : Tables L) (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)
    (K : Fin D.mesh.count) : CellBlocks (CellVars D R K) :=
  let s := L.cell K
  let t := w K
  let P := bandFields L w K
  let box := D.mesh.box K
  let mode := realColumn s t.modeScalars
  let field := AssemblyElimination.eval box
  let cell (j : Fin 8) := t.cellScalars (vecCoord j)
  let B : CellBlocks (CellVars D R K) :=
  { potentialKept := decodeSquare (L.var K) t.potentialKept
    pairingKept := decodeSquare (L.var K) t.pairingKept
    top := AssemblyElimination.canonicalTop K (budget L w K)
    bandWeight := fun ι j => realColumn s t.bandWeight j ι
    potentialSource := fun ι v p j => field (P.potential ι v j) p
    pairingSource := fun ι v p j => field (P.pairing ι v j) p
    rowCount := s.rows
    rowMap := fun i v => t.rowMap (pairCoord i (L.var K v))
    rowBand := fun i ι p j => field (P.row i ι j) p
    rowWeight := decodeSquare (Equiv.refl _) t.rowWeight
    leakModes := flagSet s t.labelFlags 0
    leakCurl := mode 0
    leakVel := mode 1
    leakStrain := mode 2
    potentialStrainCost := mode 3
    potentialVelCost := mode 4
    potentialCurlCost := mode 5
    pairingStrainCost := mode 6
    rowStrainCost := mode 7
    rowVelCost := mode 8
    bandMap := fun ι v p j => field (P.map ι v j) p
    bandSlack := cell 0
    rowFull := decodeSquare (Equiv.refl _) t.rowFull
    budget := budget L w K
    topBlock := AssemblyElimination.canonicalTopBlock K
    rowLabel := fun i => (t.rowLabels (pairCoord i 0), t.rowLabels (pairCoord i 1))
    rowTest := t.rowTests
    rowTailTest := fun i ι p j => (tailPoly L w K i ι j).eval box p
    leakWeight := mode 9
    rowKappaCost := cell 1
    actuatorModel := actuatorModel K
    actuatorRows := flagSet s t.labelFlags 1
    actuatorCost := cell 2
    actuatorErr := cell 3
    freqCost := mode 10
    errorCost := cell 4
    deactCost := cell 5
    longLowCost := cell 6
    longHighCost := cell 7
    bandCurlAllowance := mode 11
    bandVelAllowance := mode 12 }
  { B with rowTailTest := fun i ι p j =>
      if box.IsAxis ∧ p.1 = 0 then B.rowTailTest i ι p j - rowCrossTest D K B i ι p j
      else B.rowTailTest i ι p j }

def decodeAssembly (L : Axes D R) (w : Tables L)
    (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space) : AssemblyEntry D R :=
  ⟨decodeBlocks L w actuatorModel⟩

theorem bandFields_matches (L : Axes D R) (w : Tables L)
    (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space) (K : Fin D.mesh.count)
    (support : Finset Label) :
    (bandFields L w K).Matches (B := (decodeAssembly L w actuatorModel).blocks K)
      (D.mesh.box K) support :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem sources_outside (L : Axes D R) (w : Tables L)
    (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space) (K : Fin D.mesh.count)
    (ι : Label) (h : ι ∉ (L.cell K).modes) (v : CellVars D R K) (p : ℝ × ℝ) (j : Fin 12) :
    let b := (decodeAssembly L w actuatorModel).blocks K
    b.potentialSource ι v p j = 0 ∧ b.pairingSource ι v p j = 0 ∧ b.bandMap ι v p j = 0 := by
  simp only [decodeAssembly, decodeBlocks, bandFields, coefficients_of_not_mem _ _ _ h,
    AssemblyElimination.eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, and_self]

def tailPolys (L : Axes D R) (w : Tables L) (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space) :
    AssemblyRows.TailPolys (decodeAssembly L w actuatorModel) :=
  fun K i ι j => tailPoly L w K i ι.1 j

theorem rowTail_eq (L : Axes D R) (w : Tables L)
    (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space) (K : Fin D.mesh.count)
    (i : Fin (L.cell K).rows) (ι : Label) (p : ℝ × ℝ) (j : Fin 12) :
    let B := (decodeAssembly L w actuatorModel).blocks K
    let bulk := (tailPoly L w K i ι j).eval (D.mesh.box K) p
    B.rowTailTest i ι p j =
      if (D.mesh.box K).IsAxis ∧ p.1 = 0 then bulk - rowCrossTest D K B i ι p j else bulk :=
  rfl

theorem tailPolys_matches (L : Axes D R) (w : Tables L)
    (actuatorModel : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)
    (mesh : IsCellMesh D.mesh) : (tailPolys L w actuatorModel).Matches := by
  constructor
  · intro K i ι j
    filter_upwards [AssemblyRows.ae_radial_ne_zero (D.mesh.box K)] with p hp
    rw [rowTail_eq L w actuatorModel K i ι.1 p j, ite_eq_right (fun h => hp h.2)]
    rfl
  · intro K i ι j
    obtain ⟨a, ha⟩ := AssemblyRows.TailPolys.bounded_eval (D.mesh.box K) (tailPoly L w K i ι.1 j)
    obtain ⟨b, hb⟩ := AssemblyRows.rowCrossTest_bounded K (mesh.box_valid K)
      ((decodeAssembly L w actuatorModel).blocks K) i ι.1 j
    refine ⟨max a (a + b), fun p hp => ?_⟩
    rw [rowTail_eq L w actuatorModel K i ι.1 p j]
    split_ifs
    · exact (norm_sub_le _ _).trans ((add_le_add (ha p hp) (hb p hp)).trans (le_max_right _ _))
    · exact (ha p hp).trans (le_max_left _ _)

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks
