import Translation.AssemblyGammaNativeRange
import Translation.InstanceDataReductionNativeInputs
import Translation.TreeGaugeDirectionMaps
import Translation.TreeGaugeStack

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates RealNode TreeCandidate.Program
open ComplexNode (CMat CVec)
open TreeCandidate
open CellCalculusRecord (FiniteLayout Native NativeVar)
open TreeGaugePhysical (Queries)
open CellReductionCredit (constant)
open private gatherOn gatherOn_read from Translation.TreeGaugeDirectionMaps
open private headEntry headEntry_at from Translation.AssemblyGammaNativeRange

noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}
variable {p : Static.Plan l} {P : TensorTy}

abbrev NativeLabels (shift : RowShift.Layout n) (K : Fin n) := (shift.mesh.cells K).resolved
abbrev nativeLabelCount (shift : RowShift.Layout n) (K : Fin n) :=
  Fintype.card (NativeLabels shift K)

private def embeddingAddress (l : FiniteLayout Q shift k) (K : Fin n) (i : Fin (l.rowCount K)) :
    Fin l.embeddingCount :=
  l.embeddingRow ⟨K, (l.cellRow K).symm i⟩

/-- Select the signed tree's slaved columns at the original cell coordinates. -/
def nativeSlavedTable (p : Static.Plan l) (tree : Values P p.Data) (K : Fin n) :
    Values P (CMat (l.rowCount K) p.slaved) :=
  gatherOn tree
    (tree.pipeMaps (Packed.complexMatrix (rows := l.embeddingCount) (cols := p.width)
      (Packed.fieldOffset 0 p.compiler.sharedFields 0)))
    (embeddingAddress l K) (fun a => finSumFinEquiv (.inl a))

theorem nativeSlavedTable_at (p : Static.Plan l) (tree : Values P p.Data) (w : Tensor P)
    (K : Fin n) (i : Fin (l.rowCount K)) (j : Fin p.slaved) :
    read (nativeSlavedTable p tree K) w (pairCoord i j) =
      read (tree.pipeMaps (Packed.complexMatrix (rows := l.embeddingCount) (cols := p.width)
        (Packed.fieldOffset 0 p.compiler.sharedFields 0))) w
        (pairCoord (embeddingAddress l K i) (finSumFinEquiv (.inl j))) := by
  unfold nativeSlavedTable
  exact gatherOn_read _ _ _ _ _ _ _

/-- Read one cell in the native gauge query table. -/
def nativeGaugeTable (p : Static.Plan l) (tree : Values P p.Data)
    (q : Queries P l.embeddingCount terms p.keys) (K : Fin n) :
    Values P (CMat (l.rowCount K) p.gaugeClasses) :=
  gatherOn tree (q.complexDirection tree p.gauge p.ends) (embeddingAddress l K) id

theorem nativeGaugeTable_at (p : Static.Plan l) (tree : Values P p.Data)
    (q : Queries P l.embeddingCount terms p.keys) (w : Tensor P)
    (K : Fin n) (i : Fin (l.rowCount K)) (j : Fin p.gaugeClasses) :
    read (nativeGaugeTable p tree q K) w (pairCoord i j) =
      read (q.complexDirection tree p.gauge p.ends) w (pairCoord (embeddingAddress l K i) j) := by
  unfold nativeGaugeTable
  exact gatherOn_read _ _ _ _ _ _ _

/-- Reuse the same pressure face primitives used by the gauge checks. -/
def nativeHeadVector (l : FiniteLayout Q shift k) (q : Queries P l.embeddingCount terms keys)
    (K : Fin n) : Values P (Vec (l.rowCount K)) :=
  TreeGaugePhysical.stackScalars fun i => headEntry q.input.unit (embeddingAddress l K i)

theorem nativeHeadVector_at (l : FiniteLayout Q shift k) (q : Queries P l.embeddingCount terms keys)
    (w : Tensor P) (K : Fin n) (i : Fin (l.rowCount K)) :
    read (nativeHeadVector l q K) w (vecCoord i) =
      read q.input.unit w (vecCoord (embeddingAddress l K i)) := by
  rw [nativeHeadVector, TreeGaugePhysical.stackScalars_read]
  exact headEntry_at _ _ _

def nativeActive (z : TreeRowNative.Plan p) (K : Fin n) (i : Fin (l.rowCount K)) : Bool :=
  match (l.cellRow K).symm i with
  | .inl (.inl a) => (z.reason K a).active
  | _ => false

def nativeAllowImaginary (l : FiniteLayout Q shift k) (K : Fin n) (i : Fin (l.rowCount K)) : Bool :=
  match (l.cellRow K).symm i with
  | .inl _ => true
  | .inr _ => false

def nativeHeadLabel (l : FiniteLayout Q shift k) (q : Queries P l.embeddingCount terms keys)
    (K : Fin n) (i : Fin (l.rowCount K)) :
    Option (Fin (nativeLabelCount shift K)) :=
  let r := embeddingAddress l K i
  if q.active r then
    if h : (q.address r).1 ∈ NativeLabels shift K then
      some (Fintype.equivFin _ ⟨(q.address r).1, h⟩)
    else none
  else none

/-- The same masked head table can be used in the matrix data checks. -/
def nativeHeadTable (l : FiniteLayout Q shift k) (q : Queries P l.embeddingCount terms keys)
    (K : Fin n) : Values P (CMat (l.rowCount K) (nativeLabelCount shift K)) :=
  AssemblyRows.RowMapProgram.stack fun i j =>
    (if nativeHeadLabel l q K i == some j then headEntry (nativeHeadVector l q K) i
      else constant 0, constant 0)

theorem nativeHeadTable_at (l : FiniteLayout Q shift k) (q : Queries P l.embeddingCount terms keys)
    (w : Tensor P) (K : Fin n) (i : Fin (l.rowCount K)) (j : Fin (nativeLabelCount shift K)) :
    read (nativeHeadTable l q K) w (pairCoord i j) =
      if nativeHeadLabel l q K i == some j then (read (nativeHeadVector l q K) w (vecCoord i) : ℂ) else 0 := by
  rw [nativeHeadTable, AssemblyRows.RowMapProgram.stack_at]
  split_ifs <;> (apply Complex.ext <;> simp [headEntry_at])

def nativeRangeOn (z : TreeRowNative.Plan p) (tree : Values P p.Data)
    (q : Queries P l.embeddingCount terms p.keys) (K : Fin n) :
    Values P (CMat (l.rowCount K)
      (rangeWidth (l.rowCount K) p.slaved p.gaugeClasses (nativeLabelCount shift K))) :=
  nativeRangeMap (nativeSlavedTable p tree K) (nativeGaugeTable p tree q K)
    (nativeHeadVector l q K) (nativeActive z K) (nativeAllowImaginary l K) (nativeHeadLabel l q K)

open InstanceData.Reduction.Native (Sources InputLayout)

abbrev nativeInputRange (s : InstanceData.Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a)
    (q : Queries P (a.cells.forReduction s a.reduction).embeddingCount terms v.tree.keys)
    (K : Fin n) :=
  nativeRangeOn v.rowPlan v.treeInput q K

end
end AlpogeBuckmaster.Translation.AssemblyGamma
