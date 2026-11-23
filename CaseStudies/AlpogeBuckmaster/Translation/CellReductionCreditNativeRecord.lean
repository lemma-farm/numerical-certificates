import Translation.CellReductionCredit
import Translation.CellReductionCreditNativeDatum

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode EnergyLeaf Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open CellCalculusRecord (FiniteLayout Fields)
open TreeCandidate.Packed (creditIndex creditPatchWithPins_at)
open private paperCreditCount paperCreditPatch from Translation.TreeCandidateRecord
noncomputable section

variable {P : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout P shift k}

private theorem paperOwner (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) (j : Fin (f.toPaper D same).creditCount)
    (r : Fin ((f.toPaper D same).creditPatch j).dataCount) :
    ((f.toPaper D same).creditOwner j r).cast (congrArg CellMesh.count same).symm =
      f.creditOwner (j.cast (paperCreditCount f D same))
        (r.cast (congrArg Bridge.CreditPatch.dataCount (paperCreditPatch f D same j))) := by
  subst M
  rfl

private theorem owner_eq (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (j : Fin (l.decodeWithPins w D same).creditCount)
    (r : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) :
    let R := l.decodeWithPins w D same
    let jp := creditIndex l w D same j
    let rp := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j))
    (R.creditOwner j r).cast (congrArg CellMesh.count same).symm = l.creditOwner jp rp :=
  paperOwner (l.fields w D same) (l.withCharges w D same) same j r

private def owner (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (j : Fin (l.decodeWithPins w D same).creditCount)
    (r : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) : Fin n :=
  l.creditOwner (creditIndex l w D same j)
    (r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j)))

/-- Native credit rows use the canonical mode layout of the actual owner
cell, with the owner read by the exact patch and datum indices. -/
theorem nativeDatumLayout (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (j : Fin (l.decodeWithPins w D same).creditCount)
    (r : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) :
    let R := l.decodeWithPins w D same
    CreditEval.datumLayout R j r =
      CellCalculusLayout.layout shift (l.toLayout.rowData w) (owner l w D same j r) (R.creditCoord j r).1.1 := by
  let R := l.decodeWithPins w D same
  let K := R.creditOwner j r
  let L := (R.creditCoord j r).1.1
  have layout_eq : R.layouts K =
      (l.fields w D same).layouts (K.cast (congrArg CellMesh.count same).symm) :=
    ((l.fields w D same).toPaper_at (l.withCharges w D same) same K).1
  have coord := owner_eq l w D same j r
  change (R.layouts K).layout L = CellCalculusLayout.layout shift (l.toLayout.rowData w) (owner l w D same j r) L
  rw [layout_eq]
  change CellCalculusLayout.layout shift (l.toLayout.rowData w) (K.cast (congrArg CellMesh.count same).symm) L = _
  exact congrArg (fun K => CellCalculusLayout.layout shift (l.toLayout.rowData w) K L) coord

private theorem nativeBox (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (j : Fin (l.decodeWithPins w D same).creditCount)
    (r : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) :
    let R := l.decodeWithPins w D same
    (CreditEval.datumLayout R j r).box = (l.toLayout.mesh w).box (owner l w D same j r) :=
  congrArg CellLayout.box (nativeDatumLayout l w D same j r)

private theorem segment_at (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (j : Fin (l.decodeWithPins w D same).creditCount)
    (r : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount)
    (f : Fin (CreditEval.datumLayout (l.decodeWithPins w D same) j r).segCount) :
    let L := CreditEval.datumLayout (l.decodeWithPins w D same) j r
    let e := nativeDatumLayout l w D same j r
    let ax := (shift.mesh.cells (owner l w D same j r)).axis
    let sf : Fin (CellCalculusLayout.sideCount ax) := f.cast (congrArg CellLayout.segCount e)
    L.segment f = CellCalculusLayout.face L.box CellCalculusLayout.intervalCoef
      (CellCalculusLayout.sideTag ax sf) := by
  let R := l.decodeWithPins w D same
  let K := owner l w D same j r
  let i := (R.creditCoord j r).1.1
  let M := CellCalculusLayout.layout shift (l.toLayout.rowData w) K i
  have go {L : CellLayout} (same : L = M) (f : Fin L.segCount) :
      L.segment f = CellCalculusLayout.face L.box CellCalculusLayout.intervalCoef
        (CellCalculusLayout.sideTag (shift.mesh.cells K).axis (f.cast (congrArg CellLayout.segCount same))) := by
    subst L
    rfl
  exact go (nativeDatumLayout l w D same j r) f

/-- The construction keeps the source coefficient bases in the same finite
parent as the patch, tree and cell-wall tables. -/
structure NativeProgram (l : FiniteLayout P shift k) (t g : ℕ) where
  testFits : ∀ j : Fin l.patchCount, (l.patch j).tests ≤ t
  dataFits : ∀ j : Fin l.patchCount, (l.patch j).dataCount ≤ g
  cover : Fin l.patchCount → CoverProgram P n
  datum : ∀ j : Fin l.patchCount, Fin (l.patch j).dataCount → NativeDatum P (l.patch j)

def NativeProgram.walls (_a : NativeProgram l t g) (j : Fin l.patchCount)
    (r : Fin (l.patch j).dataCount) : TensorMap [P] [R0,R0,R0,R0] :=
  l.toLayout.endpoints (l.creditOwner j r)

def NativeProgram.program (a : NativeProgram l t g) : Program l t g :=
  ⟨a.testFits,a.dataFits,a.cover,fun j r => (a.datum j r).datum (a.walls j r)⟩

def NativeProgram.basisRegions (a : NativeProgram l t g) : List (Region P [R0]) :=
  (List.finRange l.patchCount).flatMap fun j =>
    (List.finRange (l.patch j).dataCount).flatMap fun r => (a.datum j r).basisChecks (a.walls j r)

abbrev NativeTests (t g : ℕ) :=
  CellReduction.JointTests (CellReduction.JointTests (Tests t g) [R0]) [R0]

def NativeProgram.certificate (a : NativeProgram l t g) :
    Certificate P (NativeTests t g) :=
  CellReduction.join (CellReduction.identityView P) (CellReduction.identityView P)
    a.program.certificate (scalarCertificate a.basisRegions)

def NativeProgram.creditWitness (a : NativeProgram l t g) (w : a.certificate.witness) :
    a.program.certificate.witness := CellReduction.firstWitness _ _ _ _ w

def NativeProgram.basisWitness (a : NativeProgram l t g) (w : a.certificate.witness) :
    (scalarCertificate a.basisRegions).witness := CellReduction.lastWitness _ _ _ _ w

def NativeProgram.withBase (a : NativeProgram l t g) (baseView : TensorMap [P] [Q])
    (base : Certificate Q qs) : Certificate P (CellReduction.JointTests qs (NativeTests t g)) :=
  CellReduction.join baseView (CellReduction.identityView P) base a.certificate

def NativeProgram.baseWitness (a : NativeProgram l t g) (baseView : TensorMap [P] [Q])
    (base : Certificate Q qs) (w : (a.withBase baseView base).witness) : base.witness :=
  CellReduction.firstWitness _ _ _ _ w

def NativeProgram.nativeWitness (a : NativeProgram l t g) (baseView : TensorMap [P] [Q])
    (base : Certificate Q qs) (w : (a.withBase baseView base).witness) : a.certificate.witness :=
  CellReduction.lastWitness _ _ _ _ w

@[simp] theorem NativeProgram.baseWitness_val (a : NativeProgram l t g) (baseView : TensorMap [P] [Q])
    (base : Certificate Q qs) (w : (a.withBase baseView base).witness) :
    (a.baseWitness baseView base w).val = CellCalculusRecord.project baseView w.val := rfl

@[simp] theorem NativeProgram.nativeWitness_val (a : NativeProgram l t g) (baseView : TensorMap [P] [Q])
    (base : Certificate Q qs) (w : (a.withBase baseView base).witness) :
    (a.nativeWitness baseView base w).val = w.val := rfl

private theorem basis_in (a : NativeProgram l t g) (j : Fin l.patchCount)
    (r : Fin (l.patch j).dataCount) (c : Region P [R0])
    (mem : c ∈ (a.datum j r).basisChecks (a.walls j r)) : c ∈ a.basisRegions :=
  List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_flatMap.mpr ⟨r,List.mem_finRange r,mem⟩⟩

/-- The remaining input consists of discrete choices and comparisons on the
native layout, whose axes depend only on the static row metadata. -/
structure DatumChoice (a : NativeDatum P p) (L : CellLayout) (x : L.Datum)
    (m : ℕ) (lattice : ℤ × ℤ) (id : L.Datum ↪ ℤ) where
  source : L.modes
  face : Fin L.segCount
  test : Fin (L.degSide+2)
  row_eq : a.row.val = test.val
  harmonic : a.harmonic = decide (labelHarmonic m lattice = p.label)
  mode : a.mode = decide ((source : ℤ) = lattice.1)
  coord : a.coordinate = decide (id x = id (CellDatum.sideVelocity source face 2 test))

abbrev NativeProgram.Choices (a : NativeProgram l t g) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (s : TreeCandidate.Layout (l.decodeWithPins w D same)) (d : TreeCandidate.Tables s) :=
  let R := l.decodeWithPins w D same
  ∀ (j : Fin R.creditCount) (r : Fin (R.creditPatch j).dataCount),
    let jp := creditIndex l w D same j
    let rp := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j))
    let L := CreditEval.datumLayout R j r
    let K := owner l w D same j r
    let ax := (shift.mesh.cells K).axis
    let eq := nativeDatumLayout l w D same j r
    { b : DatumChoice (a.datum jp rp) L (R.creditCoord j r).2 D.azimuthOrder (R.creditCoord j r).1.1
        (CreditEval.leafDatumId (TreeCandidate.leafLayout s d) (R.creditOwner j r) (R.creditCoord j r).1) //
      CellCalculusLayout.sideTag ax (b.face.cast (congrArg CellLayout.segCount eq)) = (a.datum jp rp).tag }

def NativeProgram.links (a : NativeProgram l t g) (w : a.certificate.witness)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w.val = D.mesh)
    (s : TreeCandidate.Layout (l.decodeWithPins w.val D same)) (d : TreeCandidate.Tables s)
    (boxes : ∀ K, IsCellBox ((l.toLayout.mesh w.val).box K))
    (choices : a.Choices w.val D same s d) : a.program.Links w.val D same s d := by
  let R := l.decodeWithPins w.val D same
  let bw := a.basisWitness w
  constructor
  intro _R j r
  let jp := creditIndex l w.val D same j
  let rp := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w.val D same j))
  let L := CreditEval.datumLayout R j r
  let K := owner l w.val D same j r
  let A := a.datum jp rp
  let B := (choices j r).val
  have tag := (choices j r).property
  have box_eq : L.box = (l.toLayout.mesh w.val).box K := nativeBox l w.val D same j r
  have bounds : (a.walls jp rp).eval (.cons w.val .nil) = wallTuple L.box :=
    (l.toLayout.endpoints_eq w.val K).trans (congrArg wallTuple box_eq.symm)
  have hf := (segment_at l w.val D same j r B.face).trans
    (congrArg (CellCalculusLayout.face L.box CellCalculusLayout.intervalCoef) tag)
  exact A.links (a.walls jp rp) a.basisRegions bw
    (fun r h => basis_in a jp rp r h) L (R.creditCoord j r).2 D.azimuthOrder (R.creditCoord j r).1.1
    (CreditEval.leafDatumId (TreeCandidate.leafLayout s d) (R.creditOwner j r) (R.creditCoord j r).1)
    B.source B.face B.test B.row_eq B.harmonic B.mode B.coord hf bounds (Eq.mp (congrArg IsCellBox box_eq.symm) (boxes K))

/-- A passing native credit program supplies all analytical credit
inequalities and interval coefficients used by the paper. -/
def NativeProgram.checkedPacked (a : NativeProgram l t g) (w : a.certificate.witness)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w.val = D.mesh)
    (s : TreeCandidate.Layout (l.decodeWithPins w.val D same)) (c : TreeCandidate.Packed.Codes s)
    (treeMap : TensorMap [P] [TreeCandidate.Packed.Data s c])
    (boxes : ∀ K, IsCellBox ((l.toLayout.mesh w.val).box K))
    (choices : a.Choices w.val D same s
      (TreeCandidate.Packed.tables s c (CellCalculusRecord.project treeMap w.val))) :
    AlpogeBuckmaster.Translation.CellHypothesis.CreditChecks s
      (TreeCandidate.Packed.tables s c (CellCalculusRecord.project treeMap w.val)) :=
  a.program.checkedPacked (a.creditWitness w) D same s c treeMap (a.links w D same s _ boxes choices)

/-- Supply box validity from the same mesh used by the parent proof. -/
def NativeProgram.checkedPackedOnMesh (a : NativeProgram l t g) (w : a.certificate.witness)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w.val = D.mesh)
    (s : TreeCandidate.Layout (l.decodeWithPins w.val D same)) (c : TreeCandidate.Packed.Codes s)
    (treeMap : TensorMap [P] [TreeCandidate.Packed.Data s c]) (mesh : IsCellMesh D.mesh)
    (choices : a.Choices w.val D same s
      (TreeCandidate.Packed.tables s c (CellCalculusRecord.project treeMap w.val))) :
    AlpogeBuckmaster.Translation.CellHypothesis.CreditChecks s
      (TreeCandidate.Packed.tables s c (CellCalculusRecord.project treeMap w.val)) :=
  a.checkedPacked w D same s c treeMap
    (Eq.mp (congrArg (fun M : CellMesh => ∀ K, IsCellBox (M.box K)) same.symm) mesh.box_valid) choices

end
end AlpogeBuckmaster.Translation.CellReductionCredit
