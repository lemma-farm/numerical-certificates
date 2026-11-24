import Translation.AssemblyEliminationScalarProgram

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open TreeGauge (EntriesVanish productValue productValue_at)
open AssemblyRows (factorDifference)
open AssemblyElimination (readMatrix)
open private difference difference_at from Auxiliary.AssemblyRowWeights
open private staticTable start from Translation.AssemblyEliminationScalarProgram
open scoped ComplexOrder
noncomputable section
variable {rows rank : ℕ}

def gramDifference (a : Values P (CMat rows rows)) (f : Values P (CMat rank rows)) :
    Values P (CMat rows rows) :=
  (a.pairMaps f).pipeMaps (factorDifference rows rank)

private def readMatrixRect (f : Values P (CMat rank rows)) (w : Tensor P) :
    Matrix (Fin rank) (Fin rows) ℂ :=
  fun i j => TreeCandidate.Program.read f w (pairCoord i j)

theorem gram_of_test (a : Values P (CMat rows rows)) (f : Values P (CMat rank rows)) (w : Tensor P)
    (pass : EntriesVanish (TreeCandidate.Program.read (gramDifference a f) w)) :
    readMatrix (TreeCandidate.Program.read a w) =
      (readMatrixRect f w)ᴴ * readMatrixRect f w := by
  ext i j
  have h := pass.at i j
  rw [gramDifference, read_pairKernel] at h
  change difference (TreeCandidate.Program.read a w) (TreeCandidate.Program.read f w)
    (pairCoord i j) = 0 at h
  rw [difference_at] at h
  exact sub_eq_zero.mp h

private theorem product_of_inverseTest (a b : Values P (CMat n n)) (w : Tensor P)
    (pass : EntriesVanish (TreeCandidate.Program.read (inverseTable a b) w)) :
    readMatrix (TreeCandidate.Program.read a w) * readMatrix (TreeCandidate.Program.read b w) = 1 := by
  rw [inverseTable_read] at pass
  ext i j
  have h := pass.at i j
  change productValue (TreeCandidate.Program.read a w) (TreeCandidate.Program.read b w) (pairCoord i j) -
    (if i.val = j.val then 1 else 0) = 0 at h
  rw [productValue_at] at h
  simpa only [Matrix.mul_apply, Matrix.one_apply, readMatrix, Fin.val_inj] using sub_eq_zero.mp h

private theorem posDef_of_factorTests (a f g : Values P (CMat n n)) (w : Tensor P)
    (factor : EntriesVanish (TreeCandidate.Program.read (gramDifference a f) w))
    (inverse : EntriesVanish (TreeCandidate.Program.read (inverseTable g f) w)) :
    (readMatrix (TreeCandidate.Program.read a w)).PosDef := by
  let M := readMatrix (TreeCandidate.Program.read f w)
  let N := readMatrix (TreeCandidate.Program.read g w)
  have hG : N * M = 1 := product_of_inverseTest g f w inverse
  have injective : Function.Injective M.mulVec := by
    intro x y eq
    have same := congrArg N.mulVec eq
    change N *ᵥ (M *ᵥ x) = N *ᵥ (M *ᵥ y) at same
    simpa only [Matrix.mulVec_mulVec, hG, Matrix.one_mulVec] using same
  have hF : readMatrix (TreeCandidate.Program.read a w) = Mᴴ * M := gram_of_test a f w factor
  rw [hF]
  exact Matrix.PosDef.conjTranspose_mul_self M injective

def CellPlan.weightCertificate (p : CellPlan n) (v : p.Inputs P vars k)
    (factor inverse : ∀ K : Fin n, Values P (CMat (p.rows K) (p.rows K))) : Certificate P (Tests 0) :=
  certificate ((List.finRange n).flatMap fun K =>
    [matrixZeroRegion (gramDifference (p.squareView v K 3) (factor K)),
      matrixZeroRegion (inverseTable (inverse K) (factor K))])

/-- The tested factor of the actual row-weight block has a tested left inverse. -/
theorem CellPlan.rowWeight_of_witness {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (D : CellLayerData k C e m) (p : CellPlan n) (v : p.Inputs P l.rowCount k)
    (factor inverse : ∀ K : Fin n, Values P (CMat (p.rows K) (p.rows K)))
    (w : (p.weightCertificate v factor inverse).witness) (same : l.toLayout.mesh w.val = D.mesh)
    (K : Fin D.mesh.count) :
    let B := decodeBlocks (p.axes l w.val D same) (v.blockTables l w.val D same)
      (AssemblyRows.cellActuatorModel (l.withCharges w.val D same)) K
    B.rowWeight.PosDef := by
  intro B
  let i : Fin n := K.cast (congrArg CellMesh.count same).symm
  let a := p.squareView v i 3
  let tests : List (Region P (Tests 0)) := (List.finRange n).flatMap fun j =>
    [matrixZeroRegion (gramDifference (p.squareView v j 3) (factor j)),
      matrixZeroRegion (inverseTable (inverse j) (factor j))]
  let x : (certificate tests).witness := w
  have hf := vanishes_of_mem tests x (gramDifference a (factor i))
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [a]⟩)
  have hi := vanishes_of_mem tests x (inverseTable (inverse i) (factor i))
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)
  have hp := posDef_of_factorTests a (factor i) (inverse i) x.val hf hi
  have read : TreeCandidate.Program.read a w.val = (v.blockTables l w.val D same K).rowWeight := by
    have h := congrArg (fun t : (p.cell l.rowCount i).Tables => t.rowWeight)
      (v.blockTables_static l w.val D same K)
    refine Eq.trans ?_ h.symm
    exact read_pipeMaps _ _ _
  exact Eq.mp (congrArg (fun t : Tensor (CMat (p.rows i) (p.rows i)) =>
    (readMatrix t).PosDef) read) hp

/-- The exact algebraic and scalar checks share one premise on the cell tensor. -/
def CellPlan.staticEliminationCertificate (p : CellPlan n) (v : p.Inputs P vars k)
    (mesh : CellMesh.Layout n) (order : ℕ)
    (factor inverse : ∀ K : Fin n, Values P (CMat (p.rows K) (p.rows K))) :
    Certificate P (Tests 0) where
  premise := (p.inverseCertificate v).premise
  conclusion := (p.inverseCertificate v).conclusion.inter
    ((p.bandCertificate v mesh order).conclusion.inter (p.weightCertificate v factor inverse).conclusion)

theorem CellPlan.staticElimination_of_witness {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (D : CellLayerData k C e m) (p : CellPlan n) (v : p.Inputs P l.rowCount k) (order : ℕ)
    (factor inverse : ∀ K : Fin n, Values P (CMat (p.rows K) (p.rows K)))
    (w : (p.staticEliminationCertificate v shift.mesh order factor inverse).witness)
    (same : l.toLayout.mesh w.val = D.mesh) (order_eq : D.azimuthOrder = order) (K : Fin D.mesh.count) :
    let L := p.axes l w.val D same
    let W := v.blockTables l w.val D same
    let B := decodeBlocks L W (AssemblyRows.cellActuatorModel (l.withCharges w.val D same)) K
    EntriesVanish (rowInverseResidual L W K) ∧ B.rowWeight.PosDef ∧
    (0 ≤ B.bandSlack ∧ B.bandSlack < 1) ∧
    (∀ ι ∈ D.mesh.band K,
      (labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1) ∧
      ∀ j : Fin 12, if 9 ≤ j.val then 0 ≤ B.bandWeight ι j else 0 < B.bandWeight ι j) := by
  intro L W B
  let a := p.inverseCertificate v
  let b := p.bandCertificate v shift.mesh order
  let f := p.weightCertificate v factor inverse
  have pass (xs : Tuple Tensor (Tests 0)) (h : a.premise.Mem w.val xs) :
      a.conclusion.Mem w.val xs ∧ b.conclusion.Mem w.val xs ∧ f.conclusion.Mem w.val xs := by
    have h1 := (Region.inter_mem a.conclusion (b.conclusion.inter f.conclusion) w.val xs).mp (w.property xs h)
    exact ⟨h1.1, (Region.inter_mem b.conclusion f.conclusion w.val xs).mp h1.2⟩
  let x : a.witness := ⟨w.val, fun xs hx => (pass xs hx).1⟩
  let y : b.witness := ⟨w.val, fun xs hx => (pass xs hx).2.1⟩
  let z : f.witness := ⟨w.val, fun xs hx => (pass xs hx).2.2⟩
  exact ⟨(p.inverse_of_witness l D v x same K).1, p.rowWeight_of_witness l D v factor inverse z same K,
    p.band_of_witness l D v order y same order_eq K⟩

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
