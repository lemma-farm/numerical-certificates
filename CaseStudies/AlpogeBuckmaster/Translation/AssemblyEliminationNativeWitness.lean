import Translation.AssemblyEliminationNativeSchedule
import Translation.AssemblyEliminationNativeForms

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open CellReduction (identityView firstWitness lastWitness)
open private mesh_band_cast from Translation.AssemblyEliminationScalarProgram
open private matrixEntries matrixEta from Translation.AssemblyGammaNativeResiduals
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges CellPlan.axes CellPlan.cell

set_option maxHeartbeats 1800000 in
theorem CellPlan.eliminationChecks_of_nativeWitness {shift : RowShift.Layout n}
    (l : FiniteLayout P shift k) (D : CellLayerData k C e m) (p : CellPlan n) (v : p.Inputs P l.rowCount k)
    (order : ℕ) (cols : Fin n → ℕ)
    (range : ∀ K, Values P (CMat (l.rowCount K) (cols K)))
    (energy : ∀ K, Values P (CMat (l.rowCount K) (l.rowCount K)))
    (value : Tensor P)
    (passing : IncludedAt value
      (p.nativeEliminationCertificate v shift.mesh order (p.formViews l v order cols range energy)).premise
      (p.nativeEliminationCertificate v shift.mesh order (p.formViews l v order cols range energy)).conclusion)
    (same : l.toLayout.mesh value = D.mesh) (order_eq : D.azimuthOrder = order)
    {T : TreeEntry (l.withCharges value D same) (l.decodeWithPins value D same)}
    (s : Seeds (l.withCharges value D same) (l.decodeWithPins value D same) T)
    (columns : ∀ K, RangeColumn T K ≃ Fin (cols (K.cast (congrArg CellMesh.count same).symm)))
    {treeRows : Fin D.mesh.count → ℕ} {total treeWidth nulls : ℕ}
    (tree : SignedTree.LeafLayout T treeRows total treeWidth nulls)
    (raw : SignedTree.LeafTables (l.decodeWithPins value D same) treeRows total treeWidth nulls)
    (matchTree : raw.Matches tree)
    (tables : ∀ K, CellEnergyTables (l.withCharges value D same) K)
    (linkRange : ∀ K, let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
      let e := (p.axes l value D same).var K
      ∀ i u, TreeCandidate.Program.read (range idx) value (pairCoord i u) =
        rowRangeMatrixWithHead s.rows K
          (finiteHeadUnit (D := l.withCharges value D same) (R := l.decodeWithPins value D same) K)
          (e.symm i) ((columns K).symm u))
    (linkEnergy : ∀ K, let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
      let e := l.paperRow value D same K
      let R := l.decodeWithPins value D same
      ∀ i j : Fin (l.rowCount idx), CellCalculusRecord.project (energy idx) value (pairCoord i j) =
        EnergyLeaf.finiteEnergyLeafForm R K (tables K).basis ((tables K).mode R) (e.symm i) (e.symm j)) :
    EliminationChecks (p.axes l value D same) (v.blockTables l value D same) s columns tree raw tables := by
  let F := p.formViews l v order cols range energy
  let w : (p.nativeEliminationCertificate v shift.mesh order F).witness := ⟨value, passing⟩
  let static : (p.guards v shift.mesh order).certificate.witness :=
    firstWitness (identityView P) (identityView P) _ _ w
  let fw : (F.checks shift.mesh).certificate.witness :=
    lastWitness (identityView P) (identityView P) _ _ w
  let L := p.axes l value D same
  let W := v.blockTables l value D same
  have facts K := p.guards_of_witness l D v order static same order_eq K
  refine ⟨fun K => (facts K).1,?_⟩
  intro K
  apply ComputedFormTests.checked _ (facts K).2.1 (facts K).2.2.1 (facts K).2.2.2
  let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
  let t := eliminationTable L W s columns tree raw tables K
  let e := L.var K
  have turn : ∀ ι ∈ D.mesh.band K, labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1 :=
    fun ι mem => ((facts K).2.2.2 ι mem).1
  have band : (shift.mesh.cells idx).band = D.mesh.band K := mesh_band_cast same K
  have energyRead : matrixOfTensor (TreeCandidate.Program.read (energy idx) value) =
      (EnergyLeaf.finiteEnergyLeafForm (l.decodeWithPins value D same) K
        (tables K).basis ((tables K).mode (l.decodeWithPins value D same))).submatrix e.symm e.symm :=
    Matrix.ext (linkEnergy K)
  have formRead := p.remainderView_at l value D same v order order_eq K turn s columns tree raw matchTree
    tables cols range energy energyRead
  have href : (range idx).eval (.cons value .nil) = .cons (matrixEntries (t.range.submatrix e.symm id)) .nil := by
    rw [readTuple]
    congr 1
    funext o
    let i : Fin (l.rowCount idx) := o 0
    let j : Fin (cols idx) := o 1
    have pair : pairCoord i j = o := matrixEta o
    rw [← pair]
    exact linkRange K i j
  apply F.computedTests shift.mesh fw idx t e rfl rfl rfl band href formRead
  · exact p.dominanceNative_at l value D same v order order_eq K turn cols range energy
  · intro ι j u
    funext o
    let x : Fin (p.degree idx + 2) := o 0
    let y : Fin (p.degree idx + 2) := o 1
    have pair : pairCoord x y = o := matrixEta o
    rw [← pair]
    let col : Fin (cols idx) := u
    change TreeCandidate.Program.read (p.zeroErrorView v (l.toLayout.endpoints idx) idx (range idx)
      order ι.val j col) value (pairCoord x y) = _
    refine (p.zeroErrorView_at l value D same v order order_eq K ι j col (turn ι ι.property)
      (range idx) x y).trans ?_
    unfold zeroErrorTable
    congr 1
    let err := fun V => t.fields.errorPoly (D.mesh.box K) (labelAzimuth D.azimuthOrder ι) ι
      (((decodeEntries L W s).assembly.blocks K).bandWeight ι (gradSlot j)) V j x y
    change (∑ b : Fin (l.rowCount idx),
      TreeCandidate.Program.read (range idx) value (pairCoord b col) * err (e.symm b)) =
      ∑ b, t.range b u * err b
    calc
      _ = ∑ b : Fin (l.rowCount idx), t.range (e.symm b) u * err (e.symm b) := by
        apply Finset.sum_congr rfl
        intro b _
        exact congrArg (fun x => x * err (e.symm b)) (linkRange K b col)
      _ = _ := Equiv.sum_comp e.symm (fun b => t.range b u * err b)

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
