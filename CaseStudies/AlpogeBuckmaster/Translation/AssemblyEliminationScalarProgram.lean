import Translation.AssemblyEliminationInverseProgram

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open TreeCandidate.Packed (fieldOffset realScalar)
open private fields cellTables from Translation.AssemblyCellBlockPack
open private start_cast from Translation.AssemblyEliminationInverseProgram
open AssemblyElimination (weakTable positiveTable)
open private addSlack_eval from Auxiliary.AssemblyEliminationChecks
noncomputable section

set_option maxHeartbeats 900000

variable {testWidth : ℕ}

private def start (p : CellPlan n) (vars : Fin n → ℕ) (K : Fin n) : ℕ :=
  (((List.finRange n).take K.val).map fun i => (fields (p.cell vars i)).sum).sum

private def staticTable (p : CellPlan n) (v : p.Inputs P vars k) (w : Tensor P) (K : Fin n) :
    (p.cell vars K).Tables :=
  cellTables _ (v.codes K) (start p vars K) (TreeCandidate.Program.read v.blocks w)

private theorem table_cast (e : a = b) (f : Values P (CVec a)) (w : Tensor P)
    (cell : CellAxes) (codes : Codes cell) (off : ℕ) :
    cellTables cell codes off (TreeCandidate.Program.read (e ▸ f : Values P (CVec b)) w) =
      cellTables cell codes off (TreeCandidate.Program.read f w) := by
  subst b
  rfl

theorem CellPlan.Inputs.blockTables_static {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k) (K : Fin D.mesh.count) :
    v.blockTables l w D same K =
      staticTable p v w (K.cast (congrArg CellMesh.count same).symm) := by
  let atCell : Fin n := K.cast (congrArg CellMesh.count same).symm
  let view := ((p.width_axes l w D same).symm ▸ v.blocks : Values P (CVec (Packed.width (p.axes l w D same))))
  have offset_eq : (((List.finRange D.mesh.count).take K.val).map
      (fun i => (fields ((p.axes l w D same).cell i)).sum)).sum = start p l.rowCount atCell :=
    start_cast (congrArg CellMesh.count same) K (fun i => (fields (p.cell l.rowCount i)).sum)
  exact (congrArg (fun off => cellTables (p.cell l.rowCount atCell) (v.codes atCell) off
    (TreeCandidate.Program.read view w)) offset_eq).trans
    (table_cast (p.width_axes l w D same).symm v.blocks w _ _ _)

private def zeroScalar : Values P R0 :=
  tensorMap [_w] =>
    letTensor z : R0 := ∑ᵀ over [] => 0;
    yieldTensors [z]

private def evalScalar (v : Tensor R0) : ℝ := v (fun i => Fin.elim0 i)

private def realEntry (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n) (field entry : ℕ) :
    Values P R0 :=
  v.blocks.pipeMaps (realScalar (fieldOffset (start p vars K) (fields (p.cell vars K)) field + entry))

private def bandEntry (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n) (ι : Label)
    (j : Fin 12) : Values P R0 :=
  if h : ι ∈ p.modes K then realEntry p v K 6 ((p.modeIndex K ⟨ι,h⟩).val * 12 + j.val)
  else zeroScalar

private theorem vectorEntry_read (a : Tensor (CVec total)) (off : ℕ) (j : Fin n) :
    evalScalar (TreeCandidate.Program.read (realScalar (off+j.val)) a) =
      TreeCandidate.Program.read (TreeCandidate.Packed.realVector off) a (vecCoord j) := by
  change (∑ u : Coord [total], (((if (u 0).val - ((off + j.val : ℕ) : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) *
    (a u).re)) = (∑ u : Coord [total],
      (((if (u 0).val - ((off : ℤ) + j.val) = 0 then 1 else 0 : ℤ) : ℝ) * (a u).re))
  simp only [Nat.cast_add]

private theorem matrixEntry_read (a : Tensor (CVec total)) (off : ℕ) (i : Fin r) (j : Fin cols) :
    evalScalar (TreeCandidate.Program.read (realScalar (off+i.val*cols+j.val)) a) =
      TreeCandidate.Program.read (TreeCandidate.Packed.realMatrix off) a (pairCoord i j) := by
  change (∑ u : Coord [total], (((if (u 0).val - ((off+i.val*cols+j.val : ℕ) : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) *
    (a u).re)) = (∑ u : Coord [total],
      (((if (u 0).val - ((off : ℤ) + i.val * cols + j.val) = 0 then 1 else 0 : ℤ) : ℝ) * (a u).re))
  simp only [Nat.cast_add, Nat.cast_mul]

private theorem bandEntry_eq (p : CellPlan n) (v : p.Inputs P vars k) (w : Tensor P)
    (K : Fin n) (ι : Label) (j : Fin 12) :
    evalScalar (TreeCandidate.Program.read (bandEntry p v K ι j) w) =
      realColumn (p.cell vars K) (staticTable p v w K).bandWeight j ι := by
  by_cases h : ι ∈ p.modes K
  · have h' : ι ∈ (p.cell vars K).modes := h
    rw [bandEntry, dite_eq_left h, realEntry, read_pipeMaps, realColumn,
      CellAxes.lookup_of_mem _ _ _ h']
    let off := fieldOffset (start p vars K) (fields (p.cell vars K)) 6
    let i := p.modeIndex K ⟨ι,h⟩
    let a := TreeCandidate.Program.read v.blocks w
    change evalScalar (TreeCandidate.Program.read (realScalar (off+(i.val*12+j.val))) a) =
      TreeCandidate.Program.read (TreeCandidate.Packed.realMatrix off) a (pairCoord i j)
    rw [← Nat.add_assoc]
    exact matrixEntry_read a off i j
  · have h' : ι ∉ (p.cell vars K).modes := h
    simp only [bandEntry, dite_eq_right h, realColumn, CellAxes.lookup_of_not_mem _ _ _ h']
    rfl

private def scalarPassRegion (m : Values P R0) (weak : Bool) : Region P (Tests testWidth) :=
  if weak then
    fromKernel (ss := [[]]) ((static m).pairMaps slack) AssemblyElimination.addSlack
  else ⟨[[]], static m⟩

private theorem scalarPass_of_mem (rs : List (Region P (Tests testWidth))) (w : (certificate rs).witness)
    (m : Values P R0) (weak : Bool) (member : scalarPassRegion m weak ∈ rs) :
    if weak then 0 ≤ evalScalar (TreeCandidate.Program.read m w.val)
    else 0 < evalScalar (TreeCandidate.Program.read m w.val) := by
  let o : Coord [] := fun i => Fin.elim0 i
  cases weak with
  | false =>
    have h := witness_mem rs w _ member (fun _ => 0) 1 zero_lt_one
    change allPositive [[]] ((static m).eval (.cons w.val (tests (fun _ => 0) 1))) at h
    rw [static_eval, readTuple] at h
    exact h.1 o
  | true =>
    change 0 ≤ evalScalar (TreeCandidate.Program.read m w.val)
    apply (nonnegative_iff_positive_slack _).mpr
    intro ε hε
    have h := witness_mem rs w _ member (fun _ => 0) ε hε
    unfold scalarPassRegion at h
    change (fromKernel (ss := [[]]) ((static m).pairMaps slack) AssemblyElimination.addSlack).Mem _ _ at h
    rw [kernel_mem, TensorMap.pairMaps_eval, static_eval, readTuple, slack_eval] at h
    have hs : 0 < (AssemblyElimination.addSlack.eval
      (.cons (TreeCandidate.Program.read m w.val) (.cons (fun _ => ε) .nil))).get .here o := h.1 o
    rw [addSlack_eval] at hs
    exact hs

private def literalScalar (z : ℤ) : Values P R0 :=
  tensorMap [_w] =>
    letTensor out : R0 := ∑ᵀ over [] => Expr.toReal (.integer z);
    yieldTensors [out]

private def oneMinus : Values R0 R0 :=
  tensorMap [a] =>
    letTensor b : R0 := ∑ᵀ over [a] => 1-a;
    yieldTensors [b]

private theorem literalScalar_read (z : ℤ) (w : Tensor P) :
    evalScalar (TreeCandidate.Program.read (literalScalar z) w) = (z : ℝ) := rfl

private theorem oneMinus_read (a : Tensor R0) :
    evalScalar (TreeCandidate.Program.read oneMinus a) = 1 - evalScalar a := by
  change (∑ i : Coord [], (1-a i)) = _
  let _ : Unique (Coord []) :=
    ⟨⟨fun i => Fin.elim0 i⟩, fun i => funext fun j => Fin.elim0 j⟩
  rw [Fintype.sum_unique]
  rfl

private def turnFlag (order : ℕ) (ι : Label) : ℤ :=
  if labelAzimuth order ι ≠ 0 ∧ labelAzimuth order ι ^ 2 ≠ 1 then 1 else 0

def CellPlan.bandChecks (p : CellPlan n) (v : p.Inputs P vars k) (mesh : CellMesh.Layout n)
    (order : ℕ) (K : Fin n) : List (Region P (Tests testWidth)) :=
  [scalarPassRegion (realEntry p v K 14 0) true,
    scalarPassRegion ((realEntry p v K 14 0).pipeMaps oneMinus) false] ++
  ((mesh.cells K).band.toList.flatMap fun ι =>
    scalarPassRegion (literalScalar (turnFlag order ι)) false ::
    (List.finRange 12).map fun j => scalarPassRegion (bandEntry p v K ι j) (decide (9 ≤ j.val)))

def CellPlan.bandCertificate (p : CellPlan n) (v : p.Inputs P vars k) (mesh : CellMesh.Layout n)
    (order : ℕ) : Certificate P (Tests 0) :=
  certificate ((List.finRange n).flatMap (p.bandChecks v mesh order))

private theorem mesh_band_cast {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    M.band (K.cast (congrArg CellMesh.count same).symm) = N.band K := by
  subst N
  rfl

/-- Scalar guards read only the actual band labels and slack of the same cell. -/
theorem CellPlan.band_of_witness {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (D : CellLayerData k C e m) (p : CellPlan n) (v : p.Inputs P l.rowCount k)
    (order : ℕ) (w : (p.bandCertificate v shift.mesh order).witness) (same : l.toLayout.mesh w.val = D.mesh)
    (order_eq : D.azimuthOrder = order) (K : Fin D.mesh.count) :
    let B := decodeBlocks (p.axes l w.val D same) (v.blockTables l w.val D same)
      (AssemblyRows.cellActuatorModel (l.withCharges w.val D same)) K
    (0 ≤ B.bandSlack ∧ B.bandSlack < 1) ∧
    (∀ ι ∈ D.mesh.band K,
      (labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1) ∧
      ∀ j : Fin 12, if 9 ≤ j.val then 0 ≤ B.bandWeight ι j else 0 < B.bandWeight ι j) := by
  intro B
  let index : Fin n := K.cast (congrArg CellMesh.count same).symm
  let list : List (Region P (Tests 0)) := (List.finRange n).flatMap (p.bandChecks v shift.mesh order)
  let x : (certificate list).witness := w
  have member {r : Region P (Tests 0)} (mem : r ∈ p.bandChecks v shift.mesh order index) : r ∈ list :=
    List.mem_flatMap.mpr ⟨index, List.mem_finRange index, mem⟩
  have hw : B.bandSlack = evalScalar (TreeCandidate.Program.read (realEntry p v index 14 0) w.val) := by
    change (v.blockTables l w.val D same K).cellScalars (vecCoord 0) = _
    have eq := congrArg (fun a : (p.cell l.rowCount index).Tables => a.cellScalars (vecCoord 0))
      (v.blockTables_static l w.val D same K)
    refine eq.trans ?_
    rw [realEntry, read_pipeMaps]
    exact (vectorEntry_read (TreeCandidate.Program.read v.blocks w.val)
      (fieldOffset (start p l.rowCount index) (fields (p.cell l.rowCount index)) 14) (0 : Fin 8)).symm
  have low := scalarPass_of_mem list x (realEntry p v index 14 0) true (member (by simp [CellPlan.bandChecks]))
  have high := scalarPass_of_mem list x ((realEntry p v index 14 0).pipeMaps oneMinus) false
    (member (by simp [CellPlan.bandChecks]))
  have hi : 0 < evalScalar (TreeCandidate.Program.read ((realEntry p v index 14 0).pipeMaps oneMinus) w.val) := high
  rw [read_pipeMaps, oneMinus_read, ← hw] at hi
  refine ⟨⟨hw ▸ low, sub_pos.mp hi⟩, ?_⟩
  intro ι present
  have band : (shift.mesh.cells index).band = D.mesh.band K := mesh_band_cast same K
  have atBand : ι ∈ (shift.mesh.cells index).band :=
    Eq.mpr (congrArg (fun s : Finset Label => ι ∈ s) band) present
  have atBandList : ι ∈ (shift.mesh.cells index).band.toList := Finset.mem_toList.mpr atBand
  have turn := scalarPass_of_mem list x (literalScalar (turnFlag order ι)) false
    (member (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ι, atBandList, List.mem_cons_self ..⟩)))
  have hturn : 0 < evalScalar (TreeCandidate.Program.read (literalScalar (turnFlag order ι)) w.val) := turn
  rw [literalScalar_read] at hturn
  constructor
  · rw [order_eq]
    by_contra hn
    rw [turnFlag, ite_eq_right hn] at hturn
    norm_num at hturn
  · intro j
    have value : B.bandWeight ι j =
        evalScalar (TreeCandidate.Program.read (bandEntry p v index ι j) w.val) := by
      exact (congrArg (fun a : (p.cell l.rowCount index).Tables =>
        realColumn (p.cell l.rowCount index) a.bandWeight j ι) (v.blockTables_static l w.val D same K)).trans
        (bandEntry_eq p v w.val index ι j).symm
    have pass := scalarPass_of_mem list x (bandEntry p v index ι j) (decide (9 ≤ j.val))
      (member (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ι, atBandList,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)⟩)))
    rw [value]
    by_cases h : 9 ≤ j.val <;> simpa [h] using pass

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
