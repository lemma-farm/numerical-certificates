import Translation.TreeGaugePressureViews
import Translation.TreeCandidateGaugeNative

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates TreeCandidate TreeCandidate.Program
open ComplexNode (CVec CMat)
open private gatherKernel gatherKernel_read from Translation.TreeCandidateGather
open private cellAddress from Translation.TreeGaugeDirections
open private partMap from Translation.TreeCandidateGaugeProgram
open TensorMap (pipeMaps_eval)
noncomputable section

private def gatherOn (tree : Values P (CVec total)) (view : Values P (CMat m n))
    (row : Fin r → Fin m) (col : Fin c → Fin n) : Values P (CMat r c) :=
  (collect (.cons view (.cons (tree.pipeMaps (Packed.intVector (fun i => (row i).val)))
    (.cons (tree.pipeMaps (Packed.intVector (fun i => (col i).val))) .nil)))).pipeMaps
      (gatherKernel m n r c)

private theorem gatherOn_read (tree : Values P (CVec total)) (view : Values P (CMat m n))
    (row : Fin r → Fin m) (col : Fin c → Fin n) (w : Tensor P) (i : Fin r) (j : Fin c) :
    Program.read (gatherOn tree view row col) w (pairCoord i j) =
      Program.read view w (pairCoord (row i) (col j)) := by
  unfold gatherOn Program.read
  rw [pipeMaps_eval]
  simp only [collect_cons_eval, read_pipeMaps]
  have rEq : Program.read (Packed.intVector (fun i => (row i).val)) (Program.read tree w) =
      fun u : Coord [r] => ((row (u 0)).val : ℤ) := Packed.intVector_read _ _
  have cEq : Program.read (Packed.intVector (fun i => (col i).val)) (Program.read tree w) =
      fun u : Coord [c] => ((col (u 0)).val : ℤ) := Packed.intVector_read _ _
  rw [rEq,cEq]
  exact gatherKernel_read _ row col i j

variable {P : TensorTy} {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}
  {s : TreeCandidate.Layout R} {c : Packed.Codes s}

private def cellMap (l : TreeCandidateGaugeProgram.Layout P s c)
    (full : Queries P s.embeddingRows terms s.keys) (K : Fin D.mesh.count) :=
  gatherOn l.tree (full.complexDirection l.tree c.gauge c.ends)
    (fun i => s.embeddingRow ⟨K,(s.cellRow K).symm i⟩) (id : Fin s.gaugeClasses → Fin s.gaugeClasses)

private def variableMap (l : TreeCandidateGaugeProgram.Layout P s c)
    (full : Queries P s.embeddingRows terms s.keys) (K : Fin D.mesh.count) :=
  gatherOn l.tree (full.complexDirection l.tree c.gauge c.ends)
    (fun i => s.embeddingRow ⟨K,.inl (.inl ((l.variableRow K).symm i))⟩)
    (id : Fin s.gaugeClasses → Fin s.gaugeClasses)

private def creditMap (l : TreeCandidateGaugeProgram.Layout P s c)
    (full : Queries P s.embeddingRows terms s.keys) (j : Fin R.creditCount) :=
  gatherOn l.tree (full.complexDirection l.tree c.gauge c.ends)
    (fun i => s.embeddingRow ⟨R.creditOwner j i,.inl (.inl (R.creditCoord j i))⟩)
    (id : Fin s.gaugeClasses → Fin s.gaugeClasses)

private def conjugateMap (l : TreeCandidateGaugeProgram.Layout P s c)
    (slave : Queries P s.slaved terms s.keys) :=
  gatherOn l.tree (slave.complexDirection l.tree c.gauge c.ends) (id : Fin s.slaved → Fin s.slaved)
    c.gauge.conjugate

private def deletedCode (l : TreeCandidateGaugeProgram.Layout P s c)
    (address : ∀ K, Fin (l.variableCount K) → Fin s.keys) (K : Fin D.mesh.count) (i : Fin (l.variableCount K)) : ℤ :=
  if ∃ b, c.gauge.labels b = ((l.variableRow K).symm i).1.1 ∧ c.gauge.deleted b = address K i then 1 else 0

/-- The cell, retained coordinate and credit directions select from a
single table in embedding-row order. The conjugate columns and masks use
the same discrete codes as the decoded tree. -/
def withDirectionQueries (l : TreeCandidateGaugeProgram.Layout P s c)
    (full : Queries P s.embeddingRows fullTerms s.keys) (slave : Queries P s.slaved slaveTerms s.keys)
    (address : ∀ K, Fin (l.variableCount K) → Fin s.keys) :
    TreeCandidateGaugeProgram.Layout P s c :=
  { l with
    direction := cellMap l full
    variableDirection := variableMap l full
    credit := creditMap l full
    deleted := fun K => l.tree.pipeMaps (Packed.intVector (deletedCode l address K))
    slavedDirection := slave.complexDirection l.tree c.gauge c.ends
    conjugateDirection := conjugateMap l slave
    imag := l.tree.pipeMaps (Packed.intVector (fun i => if s.evalImag i then 1 else 0)) }

def slavedKeyAddress (T : TreeEntry D R) (a : T.Slaved) : (ℤ × ℤ) × SkeletonKey :=
  match T.evalCell a, T.evalKappa a with
  | some ⟨K,v⟩, _ => cellAddress K (.inl (.inl v))
  | none, some _ => (0,.private_)
  | none, none => (T.skelKey a).getD (0,.private_)

theorem slavedKeyAddress_eq (T : TreeEntry D R) (a : T.Slaved) (j : Fin T.gauge.count) :
    T.gauge.dir j (slavedKeyAddress T a).1 (slavedKeyAddress T a).2 = T.varDir j a := by
  cases ha : T.evalCell a with
  | some p => rcases p with ⟨K,v⟩; simp [slavedKeyAddress, TreeEntry.varDir, ha, cellAddress,
      TreeEntry.gaugeDir, TreeGauge.rowKey]
  | none =>
    cases hk : T.evalKappa a with
    | some _ =>
      simp [slavedKeyAddress, TreeEntry.varDir, ha, hk, GaugeKey.GaugeKeyValues.dir,
        GaugeKey.GaugeKeyValues.dirReal]
    | none =>
      cases hs : T.skelKey a with
      | none => simp [slavedKeyAddress, TreeEntry.varDir, ha, hk, hs, GaugeKey.GaugeKeyValues.dir,
          GaugeKey.GaugeKeyValues.dirReal]
      | some x => rcases x with ⟨ι,key⟩; simp [slavedKeyAddress, TreeEntry.varDir, ha, hk, hs]

structure FullDirections (l : TreeCandidateGaugeProgram.Layout P s c)
    (q : Queries P s.embeddingRows terms s.keys) (w : Tensor P) : Prop where
  data : q.Matches w s.dictionary
  label : ∀ K a, (q.address (s.embeddingRow ⟨K,a⟩)).1 = (cellAddress K a).1
  key : ∀ K a, addressKey s.dictionary (q.address (s.embeddingRow ⟨K,a⟩)) = (cellAddress K a).2

structure SlavedDirections (l : TreeCandidateGaugeProgram.Layout P s c)
    (q : Queries P s.slaved terms s.keys) (w : Tensor P) : Prop where
  data : q.Matches w s.dictionary
  label : ∀ a : Fin s.slaved, (q.address a).1 = (slavedKeyAddress (TreeCandidateGaugeProgram.treeAt l w) a).1
  key : ∀ a : Fin s.slaved, addressKey s.dictionary (q.address a) =
    (slavedKeyAddress (TreeCandidateGaugeProgram.treeAt l w) a).2

theorem FullDirections.atRow (l : TreeCandidateGaugeProgram.Layout P s c)
    (q : Queries P s.embeddingRows terms s.keys) (w : Tensor P) (unique : Function.Injective s.dictionary)
    (h : FullDirections l q w) (K : Fin D.mesh.count) (a : SignedTree.CellRow R K) (j : Fin s.gaugeClasses) :
    Program.read (q.complexDirection l.tree c.gauge c.ends) w (pairCoord (s.embeddingRow ⟨K,a⟩) j) =
      (TreeCandidateGaugeProgram.treeAt l w).gaugeDir K j a := by
  rw [q.complexDirection_at l.tree w c.gauge c.ends s.dictionary unique h.data, h.label, h.key]
  rcases a with (_|_) | _ <;> rfl

theorem SlavedDirections.atRow (l : TreeCandidateGaugeProgram.Layout P s c)
    (q : Queries P s.slaved terms s.keys) (w : Tensor P) (unique : Function.Injective s.dictionary)
    (h : SlavedDirections l q w) (a : Fin s.slaved) (j : Fin s.gaugeClasses) :
    Program.read (q.complexDirection l.tree c.gauge c.ends) w (pairCoord a j) =
      (TreeCandidateGaugeProgram.treeAt l w).varDir j a := by
  rw [q.complexDirection_at l.tree w c.gauge c.ends s.dictionary unique h.data, h.label, h.key]
  exact slavedKeyAddress_eq (TreeCandidateGaugeProgram.treeAt l w) a j

theorem cellDirection_at (l : TreeCandidateGaugeProgram.Layout P s c)
    (full : Queries P s.embeddingRows fullTerms s.keys) (slave : Queries P s.slaved slaveTerms s.keys)
    (address : ∀ K, Fin (l.variableCount K) → Fin s.keys) (w : Tensor P)
    (unique : Function.Injective s.dictionary) (h : FullDirections l full w)
    (K : Fin D.mesh.count) (i : Fin (s.rows K)) (j : Fin s.gaugeClasses) :
    Program.read ((withDirectionQueries l full slave address).direction K) w (pairCoord i j) =
      (TreeCandidateGaugeProgram.treeAt l w).gaugeDir K j ((s.cellRow K).symm i) := by
  change Program.read (cellMap l full K) w (pairCoord i j) = _
  rw [cellMap, gatherOn_read]
  exact h.atRow l full w unique K ((s.cellRow K).symm i) j

theorem variableDirection_at (l : TreeCandidateGaugeProgram.Layout P s c)
    (full : Queries P s.embeddingRows fullTerms s.keys) (slave : Queries P s.slaved slaveTerms s.keys)
    (address : ∀ K, Fin (l.variableCount K) → Fin s.keys) (w : Tensor P)
    (unique : Function.Injective s.dictionary) (h : FullDirections l full w)
    (K : Fin D.mesh.count) (i : Fin (l.variableCount K)) (j : Fin s.gaugeClasses) :
    Program.read ((withDirectionQueries l full slave address).variableDirection K) w (pairCoord i j) =
      (TreeCandidateGaugeProgram.treeAt l w).gaugeDir K j (.inl (.inl ((l.variableRow K).symm i))) := by
  change Program.read (variableMap l full K) w (pairCoord i j) = _
  rw [variableMap, gatherOn_read]
  exact h.atRow l full w unique K _ j

theorem creditDirection_at (l : TreeCandidateGaugeProgram.Layout P s c)
    (full : Queries P s.embeddingRows fullTerms s.keys) (slave : Queries P s.slaved slaveTerms s.keys)
    (address : ∀ K, Fin (l.variableCount K) → Fin s.keys) (w : Tensor P)
    (unique : Function.Injective s.dictionary) (h : FullDirections l full w)
    (p : Fin R.creditCount) (i : Fin (R.creditPatch p).dataCount) (j : Fin s.gaugeClasses) :
    Program.read ((withDirectionQueries l full slave address).credit p) w (pairCoord i j) =
      (TreeCandidateGaugeProgram.treeAt l w).gaugeDir (R.creditOwner p i) j (.inl (.inl (R.creditCoord p i))) := by
  change Program.read (creditMap l full p) w (pairCoord i j) = _
  rw [creditMap, gatherOn_read]
  exact h.atRow l full w unique _ _ j

theorem conjugateDirection_at (l : TreeCandidateGaugeProgram.Layout P s c)
    (full : Queries P s.embeddingRows fullTerms s.keys) (slave : Queries P s.slaved slaveTerms s.keys)
    (address : ∀ K, Fin (l.variableCount K) → Fin s.keys) (w : Tensor P)
    (unique : Function.Injective s.dictionary) (h : SlavedDirections l slave w)
    (i : Fin s.slaved) (j : Fin s.gaugeClasses) :
    Program.read ((withDirectionQueries l full slave address).conjugateDirection) w (pairCoord i j) =
      (TreeCandidateGaugeProgram.treeAt l w).varDir (c.gauge.conjugate j) i := by
  change Program.read (conjugateMap l slave) w (pairCoord i j) = _
  rw [conjugateMap, gatherOn_read]
  exact h.atRow l slave w unique i (c.gauge.conjugate j)

theorem deletedView (l : TreeCandidateGaugeProgram.Layout P s c)
    (full : Queries P s.embeddingRows fullTerms s.keys) (slave : Queries P s.slaved slaveTerms s.keys)
    (address : ∀ K, Fin (l.variableCount K) → Fin s.keys) (w : Tensor P) (K : Fin D.mesh.count) :
    let l' := withDirectionQueries l full slave address
    Program.read (l'.deleted K) w = TreeGauge.deletedFlags c.gauge
      (TreeCandidateGaugeProgram.kernelLayout l' w) address K := by
  intro l'
  change Program.read (l.tree.pipeMaps (Packed.intVector (deletedCode l address K))) w = _
  rw [read_pipeMaps]
  exact Packed.intVector_read (deletedCode l address K) (Program.read l.tree w)

set_option maxHeartbeats 500000 in
theorem partDirection_at (l : TreeCandidateGaugeProgram.Layout P s c)
    (full : Queries P s.embeddingRows fullTerms s.keys) (slave : Queries P s.slaved slaveTerms s.keys)
    (address : ∀ K, Fin (l.variableCount K) → Fin s.keys) (w : Tensor P)
    (unique : Function.Injective s.dictionary) (h : SlavedDirections l slave w)
    (i : Fin s.slaved) (j : Fin s.gaugeClasses) :
    Program.read (partMap (withDirectionQueries l full slave address)) w (pairCoord i j) =
      (TreeCandidateGaugeProgram.treeAt l w).varPartDir j i := by
  let v := withDirectionQueries l full slave address
  have flag : Program.read v.imag w (vecCoord i) = (if s.evalImag i then 1 else 0 : ℤ) := by
    change Program.read (l.tree.pipeMaps (Packed.intVector (fun a => if s.evalImag a then 1 else 0)))
      w (vecCoord i) = _
    rw [read_pipeMaps]
    exact congrFun (Packed.intVector_read (fun a => if s.evalImag a then 1 else 0) (Program.read l.tree w)) (vecCoord i)
  have directly : Program.read v.slavedDirection w (pairCoord i j) =
      (TreeCandidateGaugeProgram.treeAt l w).varDir j i := h.atRow l slave w unique i j
  have conjugate := conjugateDirection_at l full slave address w unique h i j
  have args : Program.read (partMap v) w =
      TreeGauge.partValue (Program.read v.imag w) (Program.read v.slavedDirection w)
        (Program.read v.conjugateDirection w) := by
    unfold Program.read partMap TreeGauge.partValue
    rw [pipeMaps_eval]
    simp only [collect_cons_eval]
    rfl
  rw [args, TreeGauge.partValue_at, flag, directly]
  erw [conjugate]
  let T := TreeCandidateGaugeProgram.treeAt l w
  change (if (if s.evalImag i then (1 : ℤ) else 0) = 0 then
      (T.varDir j i + T.varDir (c.gauge.conjugate j) i) / 2
    else (T.varDir j i - T.varDir (c.gauge.conjugate j) i) / (2 * Complex.I)) =
    (if s.evalImag i then (T.varDir j i - T.varDir (c.gauge.conjugate j) i) / (2 * Complex.I)
      else (T.varDir j i + T.varDir (c.gauge.conjugate j) i) / 2)
  cases s.evalImag i <;> simp

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
