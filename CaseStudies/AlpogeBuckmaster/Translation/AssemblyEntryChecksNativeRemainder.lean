import Translation.AssemblyEntryChecksNativeSignedGram
import Translation.AssemblyEntryChecksNativeTailGram
import Translation.AssemblyEntryChecksNativeGramStack
import Translation.AssemblyEntryChecksNativeScalarMaps
import Translation.AssemblyEntryChecksNativeOwnership

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyCellBlocks AssemblyRows
open TreeCandidate.Packed (complexMatrix intMatrix)
open private intMatrix_read from Translation.AssemblyEntryChecksNativeOwnership
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}
    (L : Axes D R) (block : Values P (CVec (AssemblyCellBlocks.Packed.width L)))
    (codes : ∀ K, AssemblyCellBlocks.Packed.Codes (L.cell K))

/-- The expected signed row family has fixed coefficients and counts.
Its actual decoded test fields and cell endpoint views are linked below. -/
def rowDictionary (K : Fin D.mesh.count) (i : Fin (L.cell K).rows) : Label × ℕ :=
  (((codes K).rowLabels i 0, (codes K).rowLabels i 1), (codes K).rowTests i)

def rowWeightMatrix (K : Fin D.mesh.count) : Values P (CMat (L.cell K).rows (L.cell K).rows) :=
  block.pipeMaps (complexMatrix (blockFieldOffset L K 3))

theorem rowWeightMatrix_eval (K : Fin D.mesh.count) (w : Tensor P) (s : Seeds D R T)
    (i j : Fin (L.cell K).rows) :
    read (rowWeightMatrix L block K) w (pairCoord i j) =
      ((decodeEntries L (AssemblyCellBlocks.Packed.tables L codes block w) s).assembly.blocks K).rowWeight i j := by
  rw [rowWeightMatrix, read_pipeMaps]
  rfl

variable {N : ℕ} (rf : RowFamily.Layout N) (row : Values P (RowFamily.Data rf))
    (K : Fin D.mesh.count) (rowK : Fin N)

def signedGramView : Values P (CMat (L.cell K).rows (L.cell K).rows) :=
  complexGrid (fun i j => row.pipeMaps
    (signedGramEntry rf rowK (rowDictionary L codes K i) (rowDictionary L codes K j)))

def testWeightView : Values P (Vec (L.cell K).rows) :=
  TreeGaugePhysical.stackScalars (fun i => row.pipeMaps (testWeight rf rowK (rowDictionary L codes K i).1))

def nativeRemainder (labels : Fin n → Label) (wall : TensorMap [P] Walls) (axis : Bool) :
    Values P (CMat (L.cell K).rows (L.cell K).rows) :=
  weightRemainderView (rowWeightMatrix L block K) (signedGramView L codes rf row K rowK)
    (testWeightView L codes rf row K rowK)
    (modeCostVector L block K (fun i => (rowDictionary L codes K i).1) 9)
    (stackGrams fun j => tailGramView L block K (labels j) axis true wall)
    (stackGrams fun j => tailGramView L block K (labels j) axis false wall)
    (modeCostVector L block K labels 7) (modeCostVector L block K labels 8)

/-- Same native row family after projecting the common parent and
transporting the static cell index. -/
structure RowSource (w : Tensor P) (source : (RowFamily.certificate rf).witness) : Prop where
  data : source.val = read row w
  box : D.mesh.box K = CellMesh.decodeBox (RowFamily.meshData rf source.val) rowK
  count : ∀ label, D.rows.testCount K label = (RowFamily.decodeRows rf source.val).testCount rowK label
  test : ∀ label i c, D.rows.testField K label i c =
    (RowFamily.decodeRows rf source.val).testField rowK label i c
  weight : ∀ label, D.rows.testWeight K label = (RowFamily.decodeRows rf source.val).testWeight rowK label

private theorem rowAddress_eq (w : Tensor P) (s : Seeds D R T) (i : Fin (L.cell K).rows) :
    rowAddress (decodeEntries L (AssemblyCellBlocks.Packed.tables L codes block w) s).assembly K i =
      rowDictionary L codes K i := by
  change ((read (intMatrix (codes K).rowLabels) (read block w) (pairCoord i 0),
    read (intMatrix (codes K).rowLabels) (read block w) (pairCoord i 1)), (codes K).rowTests i) = _
  rw [intMatrix_read, intMatrix_read]
  rfl

theorem rowDictionary_range (w : Tensor P) (s : Seeds D R T)
    (ownership : MatchesOwnership
      (decodeEntries L (AssemblyCellBlocks.Packed.tables L codes block w) s).assembly K
      (Fintype.equivFin (TestedIndex D K)).symm)
    (i : Fin (L.cell K).rows) :
    (rowDictionary L codes K i).2 < D.rows.testCount K (rowDictionary L codes K i).1 := by
  obtain ⟨index, eq⟩ := exists_ownershipEquiv _ ownership
  have address := (rowAddress_eq L block codes K w s i).symm.trans (eq i)
  rw [address]
  exact (index i).2.isLt

set_option maxHeartbeats 1000000 in
theorem nativeRemainder_eval (w : Tensor P) (s : Seeds D R T)
    (source : (RowFamily.certificate rf).witness) (hrow : RowSource (D := D) rf row K rowK w source)
    (order : Fin n ≃ D.mesh.resolved K) (wall : TensorMap [P] Walls) (axis : Bool)
    (wallMatch : wall.eval (.cons w .nil) = tailWalls (D.mesh.box K))
    (axisMatch : axis = true ↔ (D.mesh.box K).IsAxis)
    (range : ∀ i : Fin (L.cell K).rows,
      (rowDictionary L codes K i).2 < D.rows.testCount K (rowDictionary L codes K i).1) :
    let W := AssemblyCellBlocks.Packed.tables L codes block w
    let A := (decodeEntries L W s).assembly
    let tails := tailPolys L W s.actuatorModel
    read (nativeRemainder L block codes rf row K rowK (fun j => (order j).val) wall axis) w =
      weightRemainder A tails K := by
  intro W A tails
  have field (i : Fin (L.cell K).rows) : (A.blocks K).rowLabel i = (rowDictionary L codes K i).1 :=
    congrArg Prod.fst (rowAddress_eq L block codes K w s i)
  have test (i : Fin (L.cell K).rows) : (A.blocks K).rowTest i = (rowDictionary L codes K i).2 :=
    congrArg Prod.snd (rowAddress_eq L block codes K w s i)
  unfold nativeRemainder
  apply weightRemainderView_eq A tails K order w
  · exact rowWeightMatrix_eval L block codes K w s
  · intro i j
    change Fin (L.cell K).rows at i j
    let left := rowDictionary L codes K i
    let right := rowDictionary L codes K j
    refine (complexGrid_eval (fun a b => row.pipeMaps
      (signedGramEntry rf rowK (rowDictionary L codes K a) (rowDictionary L codes K b))) w i j).trans ?_
    change read (row.pipeMaps (signedGramEntry rf rowK left right)) w (fun i => i.elim0) = _
    rw [read_pipeMaps, ← hrow.data]
    rw [signedGramEntry_eval rf rowK left right source (hrow.count _ ▸ range i) (hrow.count _ ▸ range j)]
    change _ = rowGramTable A K i j
    simp only [rowGramTable, field, test]
    by_cases same : left.1 = right.1
    · rw [dite_eq_left same, ite_eq_left same]
      have mesh := RowFamily.mesh_valid rf source
      erw [CellPolynomials.testBlockMatrix_entry _ _ rowK (mesh.box_valid rowK)]
      simp only [hrow.box, hrow.test]
      rfl
    · rw [dite_eq_right same, ite_eq_right same]
  · intro i
    change Fin (L.cell K).rows at i
    refine (TreeGaugePhysical.stackScalars_read (fun i =>
      row.pipeMaps (testWeight rf rowK (rowDictionary L codes K i).1)) w i).trans ?_
    rw [read_pipeMaps, ← hrow.data, testWeight_eval, field, hrow.weight]
  · intro i
    change Fin (L.cell K).rows at i
    refine (congrFun (modeCostVector_eval L block codes w K
      (fun j => (rowDictionary L codes K j).1) 9) (vecCoord i)).trans ?_
    rw [field]
    rfl
  · intro a i j
    exact (stackGrams_eval _ w a i j).trans
      (tailGramView_eval L block codes w s.actuatorModel K (order a) axis true wall axisMatch wallMatch i j)
  · intro a i j
    exact (stackGrams_eval _ w a i j).trans
      (tailGramView_eval L block codes w s.actuatorModel K (order a) axis false wall axisMatch wallMatch i j)
  · intro a
    rw [modeCostVector_eval L block codes]
    rfl
  · intro a
    rw [modeCostVector_eval L block codes]
    rfl

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
