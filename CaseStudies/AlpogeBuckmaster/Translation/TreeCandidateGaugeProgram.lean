import Translation.TreeCandidateProgramTools
import Translation.TreeCandidatePack
import Translation.TreeRowConditions
import Translation.TreeGaugeDirections

namespace AlpogeBuckmaster.Translation.TreeCandidateGaugeProgram
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates TreeCandidate.Program
open TreeCandidate
open TreeGauge
open private variableDirection creditDirection varPartDirection
  from Translation.TreeGaugeKernel
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- These are views of the cell forms, physical pressure moments and signed
tree. Gathering the pressure directions uses the native key numbering. -/
structure Layout (P : TensorTy) (s : TreeCandidate.Layout R) (c : Packed.Codes s) where
  tree : Values P (Packed.Data s c)
  variableCount : Fin D.mesh.count → ℕ
  variableRow : ∀ K, CellVariable R K ≃ Fin (variableCount K)
  pressureRows : ℕ
  pressureRow : PressureRow R ≃ Fin pressureRows
  skeletonRows : ℕ
  skeletonRow : SkeletonRow R ≃ Fin skeletonRows
  cell : ∀ K, Values P (CMat (s.rows K) (s.rows K))
  direction : ∀ K, Values P (CMat (s.rows K) s.gaugeClasses)
  credit : ∀ j, Values P (CMat (R.creditPatch j).dataCount s.gaugeClasses)
  rowVec : ∀ K, Values P (CMat (variableCount K) s.slaved)
  variableDirection : ∀ K, Values P (CMat (variableCount K) s.gaugeClasses)
  deleted : ∀ K, Values P (Flags (variableCount K))
  imag : Values P (Flags s.slaved)
  slavedDirection : Values P (CMat s.slaved s.gaugeClasses)
  conjugateDirection : Values P (CMat s.slaved s.gaugeClasses)
  incidenceDirection : Values P (Mat s.gaugeClasses s.gaugeClasses)
  incidenceWeight : Values P (Vec s.gaugeClasses)
  incidence : Values P (Mat s.gaugeClasses s.gaugeClasses)
  coverDirection : Values P (Mat pressureRows s.gaugeClasses)
  coverMoment : Values P (Vec pressureRows)
  geometryStrict : Values P (Flags skeletonRows)
  geometryCoordinate : Values P (Vec skeletonRows)

variable {P : TensorTy} {s : TreeCandidate.Layout R} {c : Packed.Codes s}

abbrev treeAt (l : Layout P s c) (w : Tensor P) : TreeEntry D R :=
  Packed.entry s c (Program.read l.tree w)

def kernelLayout (l : Layout P s c) (w : Tensor P) :
    KernelLayout (treeAt l w) s.rows l.variableCount s.slaved :=
  ⟨s.cellRow, l.variableRow, Equiv.refl _⟩

private def liftCheck {ss : List Shape} (maps : Tuple (Values P) ts)
    (f : TensorMap (ts ++ [R0]) (ss.map fun shape => (⟨.real,shape⟩ : TensorTy))) :
    Region P (Tests width) :=
  fromKernel (ss := ss) ((static (collect maps)).pairMaps slack) f

private def product (a : Values P (CMat m n)) (b : Values P (CMat n p)) :
    Values P (CMat m p) :=
  (a.pairMaps b).pipeMaps (complexProduct m n p)

private def partMap (l : Layout P s c) : Values P (CMat s.slaved s.gaugeClasses) :=
  (collect (.cons l.imag (.cons l.slavedDirection (.cons l.conjugateDirection .nil)))).pipeMaps
    (partDirections s.slaved s.gaugeClasses)

private def zeroCheck (a : Values P (CMat m n)) : Region P (Tests width) :=
  liftCheck (ss := [[m,n]]) (.cons a .nil) (zeroEntries m n)

private def cellChecks (l : Layout P s c) (K : Fin D.mesh.count) : List (Region P (Tests s.width)) :=
  [zeroCheck (product (l.cell K) (l.direction K)),
   zeroCheck (product ((l.cell K).pipeMaps (adjoint (s.rows K))) (l.direction K)),
   liftCheck (ss := [[l.variableCount K,s.gaugeClasses]]) (.cons (l.deleted K) (.cons (l.variableDirection K)
     (.cons (product (l.rowVec K) (partMap l)) .nil))) (transportResidual (l.variableCount K) s.gaugeClasses)]

private def incidenceCheck (l : Layout P s c) : Region P (Tests s.width) :=
  liftCheck (ss := [[s.gaugeClasses],[s.gaugeClasses,s.gaugeClasses]]) (.cons l.incidenceDirection (.cons l.incidenceWeight (.cons l.incidence .nil)))
    (incidenceChecks s.gaugeClasses)

private def coverCheck (l : Layout P s c) : Region P (Tests s.width) :=
  liftCheck (ss := [[l.pressureRows]]) (.cons l.coverDirection (.cons l.coverMoment .nil)) (coverChecks l.pressureRows s.gaugeClasses)

private def geometryCheck (l : Layout P s c) : Region P (Tests s.width) :=
  liftCheck (ss := [[l.skeletonRows]]) (.cons l.geometryStrict (.cons l.geometryCoordinate .nil)) (geometry l.skeletonRows)

private def guard (b : Bool) : Region P (Tests width) :=
  ⟨[[]], tensorMap [_w,_x,_ε] =>
    letTensor test : R0 := ∑ᵀ over [] => if b then 1 else 0;
    yieldTensors [test]⟩

private def codeOK (s : TreeCandidate.Layout R) (c : Packed.Codes s) : Bool :=
  codesPass c.gauge (pressureZero ∘ s.dictionary)

private def modeOK (s : TreeCandidate.Layout R) : Bool :=
  let key (i : Fin s.slaved) := (s.slavedKey i).map (fun p => (p.1, s.dictionary p.2))
  modesPass (fun i => (s.evalCell i).isNone && (s.evalKappa i).isNone && (key i).isSome)
    (fun i => ((key i).map fun p => p.1.1).getD 0)
    (fun i => (key i).bind fun p => GaugeKey.keyMode p.2)

private def basicChecks (l : Layout P s c) : List (Region P (Tests s.width)) :=
  [incidenceCheck l, coverCheck l, geometryCheck l, guard (codeOK s c), guard (modeOK s)]

private def checks (l : Layout P s c) : List (Region P (Tests s.width)) :=
  basicChecks l ++
    (List.finRange D.mesh.count).flatMap (cellChecks l) ++
    (List.finRange R.creditCount).map (fun j => zeroCheck (l.credit j))

/-- All gauge, geometry and retained-row transport residuals share one
parent tensor. The vector query is used by the global check. -/
def certificate (l : Layout P s c) : Certificate P (Tests s.width) :=
  Program.certificate (checks l)

private def reads (w : Tensor P) : Tuple (Values P) ts → Tuple Tensor ts
  | .nil => .nil
  | .cons a t => .cons (Program.read a w) (reads w t)

private theorem collect_eval (maps : Tuple (Values P) ts) (w : Tensor P) :
    (collect maps).eval (.cons w .nil) = reads w maps := by
  induction maps with
  | nil => rfl
  | cons a t ih => rw [collect_cons_eval, ih]; rfl

private theorem liftCheck_mem {ss : List Shape} (maps : Tuple (Values P) ts)
    (f : TensorMap (ts ++ [R0]) (ss.map fun shape => (⟨.real,shape⟩ : TensorTy)))
    (w : Tensor P) (x : Fin width → ℝ) (ε : ℝ) :
    (liftCheck (ss := ss) maps f).Mem w (tests x ε) ↔
      allPositive ss (f.eval ((reads w maps).append (Tuple.cons (a := R0) (fun _ => ε) .nil))) := by
  rw [liftCheck, kernel_mem, TensorMap.pairMaps_eval, static_eval, collect_eval]
  rfl

private theorem pair_read (a : Values P A) (b : Values P B) (f : TensorMap [A,B] [E]) (w : Tensor P) :
    Program.read ((a.pairMaps b).pipeMaps f) w =
      (f.eval (.cons (Program.read a w) (.cons (Program.read b w) .nil))).get .here := by
  unfold Program.read
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, readTuple a w, readTuple b w]
  rfl

private theorem product_read (a : Values P (CMat m n)) (b : Values P (CMat n p)) (w : Tensor P) :
    Program.read (product a b) w = productValue (Program.read a w) (Program.read b w) :=
  pair_read a b _ w

private theorem adjoint_read (a : Values P (CMat n n)) (w : Tensor P) :
    Program.read (a.pipeMaps (adjoint n)) w = adjointValue (Program.read a w) := by
  unfold Program.read adjointValue
  rw [TensorMap.pipeMaps_eval, readTuple a w]
  rfl

private theorem positiveMatrix (z : Tuple Tensor [Mat m n]) (h : allPositive [[m,n]] z) :
    ∀ o, 0 < z.get .here o := by
  cases z with
  | cons z tail => cases tail; exact h.1

private theorem zeroCheck_pass (a : Values P (CMat m n)) (w : Tensor P)
    (pass : ∀ ε > 0, (zeroCheck a).Mem w (tests (fun _ : Fin width => 0) ε)) :
    EntriesVanish (Program.read a w) := by
  intro ε he
  exact positiveMatrix _ ((liftCheck_mem (ss := [[m,n]]) (.cons a .nil) (zeroEntries m n) w _ ε).1 (pass ε he))

private theorem guard_pass (l : Layout P s c) (w : (certificate l).witness) (b : Bool)
    (mem : guard b ∈ checks l) : b = true := by
  have h := witness_mem (checks l) w (guard b) mem (fun _ => 0) 1 zero_lt_one
  cases b
  · change (∀ _ : Coord [], 0 < (0 : ℝ)) ∧ True at h
    exact (lt_irrefl (0 : ℝ) (h.1 (fun i => i.elim0))).elim
  · rfl

/-- Each remaining view has this exact interpretation in the packed tree's
existing gauge and pressure tables. -/
structure Projections (l : Layout P s c) (w : Tensor P)
    (d : KernelTables (treeAt l w) s.rows l.variableCount s.slaved) : Prop where
  cell : ∀ K, Program.read (l.cell K) w = d.cell K
  direction : ∀ K, Program.read (l.direction K) w = d.direction K
  credit : ∀ j, Program.read (l.credit j) w = creditDirection d (kernelLayout l w) j
  rowVec : ∀ K, Program.read (l.rowVec K) w = d.rowVec K
  variableDir : ∀ K, Program.read (l.variableDirection K) w = variableDirection d (kernelLayout l w) K
  deleted : ∀ K, Program.read (l.deleted K) w = d.deleted K
  part : Program.read (partMap l) w = varPartDirection d (kernelLayout l w)
  incidence : ∀ ε : ℝ,
    (reads w (.cons l.incidenceDirection (.cons l.incidenceWeight (.cons l.incidence .nil)))).append
      (.cons (fun _ => ε) .nil) = gaugeIncidenceArgs (treeAt l w).gauge ε
  cover : ∀ ε : ℝ,
    (reads w (.cons l.coverDirection (.cons l.coverMoment .nil))).append
      (.cons (fun _ => ε) .nil) = gaugeCoverArgs (treeAt l w).gauge l.pressureRow ε
  geometry : ∀ ε : ℝ,
    (reads w (.cons l.geometryStrict (.cons l.geometryCoordinate .nil))).append
      (.cons (fun _ => ε) .nil) = geometryTests (rowKey R ∘ l.skeletonRow.symm) ε

private theorem cellMem (l : Layout P s c) (K : Fin D.mesh.count) (r : Region P (Tests s.width))
    (mem : r ∈ cellChecks l K) : r ∈ checks l := by
  unfold checks
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨K, List.mem_finRange K, mem⟩

set_option maxHeartbeats 450000 in
theorem kernel_of_witness (l : Layout P s c) (w : (certificate l).witness)
    (d : KernelTables (treeAt l w.val) s.rows l.variableCount s.slaved)
    (links : Projections l w.val d) : d.Passes (kernelLayout l w.val) := by
  have atCell K r hr ε he := witness_mem (checks l) w r (cellMem l K r hr) (fun _ => 0) ε he
  constructor
  · intro K
    have h := zeroCheck_pass (width := s.width) (product (l.cell K) (l.direction K)) w.val
      (fun ε he => atCell K _ List.mem_cons_self ε he)
    rwa [product_read, links.cell, links.direction] at h
  · intro K
    have h := zeroCheck_pass (width := s.width) (product ((l.cell K).pipeMaps (adjoint (s.rows K)))
      (l.direction K)) w.val (fun ε he => atCell K _ (by simp [cellChecks]) ε he)
    rwa [product_read, adjoint_read, links.cell, links.direction] at h
  · intro j
    have h := zeroCheck_pass (width := s.width) (l.credit j) w.val (fun ε he =>
      witness_mem (checks l) w _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j))) _ ε he)
    exact Eq.mp (congrArg (fun a => EntriesVanish a) (links.credit j)) h
  · intro K ε he
    let args := Tuple.cons (l.deleted K) (.cons (l.variableDirection K)
      (.cons (product (l.rowVec K) (partMap l)) .nil))
    have h := (liftCheck_mem (width := s.width) (ss := [[l.variableCount K,s.gaugeClasses]]) args (transportResidual (l.variableCount K) s.gaugeClasses)
      w.val (fun _ => 0) ε).1 (atCell K _ (by simp [args, cellChecks]) ε he)
    have e : (reads w.val args).append (.cons (fun _ => ε) .nil) =
        .cons (d.deleted K) (.cons (variableDirection d (kernelLayout l w.val) K)
          (.cons (productValue (d.rowVec K) (varPartDirection d (kernelLayout l w.val))) (Tuple.cons (a := R0) (fun _ => ε) .nil))) := by
      simp only [args, reads, Tuple.append, product_read, links.deleted, links.variableDir, links.rowVec, links.part]
    rw [e] at h
    exact positiveMatrix _ h

set_option maxHeartbeats 450000 in
/-- Replay gauge keys and transport on the entry decoded from the same packed
tree tensor. -/
theorem keyConditions_of_witness (l : Layout P s c) (w : (certificate l).witness)
    (d : KernelTables (treeAt l w.val) s.rows l.variableCount s.slaved)
    (links : Projections l w.val d)
    (rowVec : ∀ K, CellVariable R K → (treeAt l w.val).Slaved → ℂ)
    (same : d.Matches (kernelLayout l w.val) rowVec) :
    (treeAt l w.val).GaugeKeyConditions ∧ (treeAt l w.val).RealKeyConditions ∧
      (treeAt l w.val).GaugeRowTransport rowVec := by
  have base (r : Region P (Tests s.width)) (hr : r ∈ basicChecks l) (ε : ℝ) (he : 0 < ε) :=
    witness_mem (checks l) w r (by
      unfold checks
      apply List.mem_append_left
      apply List.mem_append_left
      exact hr) (fun _ => 0) ε he
  have code : codesPass c.gauge (pressureZero ∘ s.dictionary) = true :=
    guard_pass l w (codeOK s c) (by simp [checks, basicChecks])
  refine keyConditions_of_checks (T := treeAt l w.val) c.gauge s.dictionary (TreeCandidate.gauge_matches s _)
    code l.pressureRow l.skeletonRow d
    (kernelLayout l w.val) rowVec same (kernel_of_witness l w d links) ?_ ?_
    (guard_pass l w (modeOK s) (by simp [checks, basicChecks])) ?_
  · intro ε he
    have h := (liftCheck_mem (ss := [[s.gaugeClasses],[s.gaugeClasses,s.gaugeClasses]])
      (.cons l.incidenceDirection (.cons l.incidenceWeight (.cons l.incidence .nil))) (incidenceChecks s.gaugeClasses) w.val (fun _ : Fin s.width => 0) ε).1
      (base (incidenceCheck l) (by simp [basicChecks]) ε he)
    rwa [links.incidence] at h
  · intro ε he
    have h := (liftCheck_mem (ss := [[l.pressureRows]])
      (.cons l.coverDirection (.cons l.coverMoment .nil)) (coverChecks l.pressureRows s.gaugeClasses) w.val (fun _ : Fin s.width => 0) ε).1
      (base (coverCheck l) (by simp [basicChecks]) ε he)
    rwa [links.cover] at h
  · intro ε he
    have h := (liftCheck_mem (ss := [[l.skeletonRows]])
      (.cons l.geometryStrict (.cons l.geometryCoordinate .nil)) (geometry l.skeletonRows) w.val (fun _ : Fin s.width => 0) ε).1
      (base (geometryCheck l) (by simp [basicChecks]) ε he)
    rwa [links.geometry] at h

end
end AlpogeBuckmaster.Translation.TreeCandidateGaugeProgram
