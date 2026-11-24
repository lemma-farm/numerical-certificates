import Translation.TreeCandidateGaugeProgram
import Translation.TreeCandidateKeyColumns
import Translation.TreeRowReasonPartMetadata
import Translation.TreeRowReasonEvaluation
import Translation.TreeRowNativeChecks

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode Breakdown.CertCell Assembly
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open TreeCandidate.Program
open TreeCandidate.Static (KeyColumn)
open CellReductionCredit (constant scalarAt)
open TreeRowReason (TileJoinChecks tileJoin tileJoin_eval PlaneChecks planeLevel OmissionReason PartAtKey PartMetadataChecks PresentPartChecks
  presentPartMetadata metadataEqualChecks_iff)
open private liftCheck liftCheck_mem guard reads from Translation.TreeCandidateGaugeProgram
open private frameScale from Translation.TreeRowNativeChecks
open private sideField from Translation.TreeRowReasonDictionary
open private bit gaugePartMetadata_iff streamOnAxis from Translation.TreeRowReasonPartMetadata
open private evalCellFor from Translation.TreeCandidateStaticPlan
noncomputable section

private abbrev point : Coord [] := fun i => Fin.elim0 i

abbrev KeyColumns (P : TensorTy) := KeyColumn → Values P R0

def KeyColumns.Matches (cols : KeyColumns P) (v : Tensor P) (key : SkeletonKey) : Prop :=
  ∀ c, scalarAt (cols c) v = c.read key

def scalarEqual (a b : Values P R0) : Region P (Tests width) :=
  liftCheck (ss := [[]]) (.cons a (.cons b .nil)) tileJoin

private theorem scalarRead (f : Values P R0) (v : Tensor P) :
    read f v = fun _ => scalarAt f v := by
  funext o
  exact congrArg (read f v) (funext fun i => i.elim0)

set_option maxHeartbeats 450000 in
theorem scalarEqual_of_mem (a b : Values P R0) (v : Tensor P)
    (h : ∀ ε > 0, (scalarEqual (width := width) a b).Mem v (tests (fun _ => 0) ε)) :
    scalarAt a v = scalarAt b v := by
  apply TileJoinChecks.equal
  intro ε hp
  have hh := (liftCheck_mem (ss := [[]]) (.cons a (.cons b .nil)) tileJoin v (fun _ : Fin width => 0) ε).1
    (h ε hp)
  simp only [reads, Tuple.append, scalarRead] at hh
  exact hh.1 point

private def positive (a : Values P R0) : Region P (Tests width) := ⟨[[]],static a⟩

private theorem positive_of_mem (a : Values P R0) (v : Tensor P)
    (h : (positive (width := width) a).Mem v (tests (fun _ => 0) 1)) :
    0 < scalarAt a v := by
  unfold positive Region.Mem at h
  simp only [static_eval, readTuple a v] at h
  exact h.1 point

private def weakKernel : TensorMap [R0,R0] [R0] :=
  tensorMap [a,ε] =>
    letTensor pos : R0 := ∑ᵀ over [a,ε] => a + ε;
    yieldTensors [pos]

private def nonnegative (a : Values P R0) : Region P (Tests width) :=
  liftCheck (ss := [[]]) (.cons a .nil) weakKernel

private theorem nonnegative_of_mem (a : Values P R0) (v : Tensor P)
    (h : ∀ ε > 0, (nonnegative (width := width) a).Mem v (tests (fun _ => 0) ε)) :
    0 ≤ scalarAt a v := by
  by_contra hneg
  have hp : 0 < -scalarAt a v := neg_pos.mpr (lt_of_not_ge hneg)
  have hh := (liftCheck_mem (ss := [[]]) (.cons a .nil) weakKernel v (fun _ : Fin width => 0)
    (-scalarAt a v)).1 (h _ hp)
  simp only [reads, Tuple.append, scalarRead] at hh
  have bad := hh.1 point
  change 0 < (scalarAt a v + -scalarAt a v) + 0 + 0 at bad
  simp at bad

private theorem guard_of_mem (b : Bool) (v : Tensor P)
    (h : (guard (P := P) (width := width) b).Mem v (tests (fun _ => 0) 1)) : b = true := by
  cases b
  · change (∀ _ : Coord [], 0 < (0 : ℝ)) ∧ True at h
    exact (lt_irrefl 0 (h.1 point)).elim
  · rfl

/-- Discrete key data used to check the reflection and half-plane predicates. -/
inductive KeyShape where
  | velocity (component : Fin 3)
  | gradient (component : Fin 3)
  | pressure
  | corner (component : Fin 3)
  | stream
  deriving DecidableEq

def KeyShape.kind : KeyShape → ℤ
  | .velocity _ => 0
  | .gradient _ => 1
  | .pressure => 2
  | .corner _ => 3
  | .stream => 4

private def KeyShape.componentCode : KeyShape → ℤ
  | .velocity a | .gradient a | .corner a => a.val
  | _ => 0

def KeyShape.sign : KeyShape → ℤ
  | .velocity a | .corner a => if a = 0 then 1 else -1
  | .gradient a => if a = 0 then -1 else 1
  | .pressure => 1
  | .stream => -1

private def KeyShape.lowerCheck (s : KeyShape) (r : ℝ) : Prop :=
  if s.kind = 3 then 0 < r else 0 ≤ r

theorem KeyShape.public_of_kind (s : KeyShape) {q : SkeletonKey}
    (kind : (KeyColumn.kind).read q = (s.kind : ℝ)) : q ≠ .private_ := by
  rintro rfl
  cases s <;> norm_num [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read, KeyShape.kind] at kind

private theorem KeyShape.mode_of_columns (s : KeyShape) {q : SkeletonKey} {m : ℤ}
    (kind : (KeyColumn.kind).read q = (s.kind : ℝ)) (mode : (KeyColumn.mode).read q = (m : ℝ)) :
    GaugeKey.keyMode q = some m := by
  have isPublic := s.public_of_kind kind
  cases q <;> simp_all [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read, sideField, GaugeKey.keyMode]
  exact_mod_cast mode

theorem KeyShape.plane_of_columns (s : KeyShape) {q : SkeletonKey}
    (kind : (KeyColumn.kind).read q = (s.kind : ℝ)) (radial : (KeyColumn.radial).read q = 0)
    (level : (KeyColumn.level).read q = 0) : keyOnPlane q := by
  have isPublic := s.public_of_kind kind
  cases q with
  | velocity _ r | gradient _ r | pressure _ r =>
    cases r <;> simp [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read,
      sideField, keyOnPlane] at radial level ⊢
    exact level
  | corner | stream =>
    simpa only [keyOnPlane, KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read] using level
  | private_ => exact (isPublic rfl).elim

theorem planeSign_of_onPlane (q : SkeletonKey) (plane : keyOnPlane q) :
    GaugeKey.planeSign q = some (reflectionScale q : ℝ) := by
  rw [reflectionScale_eq]
  cases q <;> simp only [keyOnPlane, GaugeKey.planeSign, keyFlipSign] at plane ⊢
  all_goals rw [ite_eq_left plane]
  norm_num [frameSign]

theorem KeyShape.sign_of_columns (s : KeyShape) {q : SkeletonKey}
    (kind : (KeyColumn.kind).read q = (s.kind : ℝ))
    (component : (KeyColumn.component).read q = (s.componentCode : ℝ)) (plane : keyOnPlane q) :
    GaugeKey.planeSign q = some (s.sign : ℝ) := by
  rw [planeSign_of_onPlane q plane]
  have same : reflectionScale q = s.sign := by
    cases s <;> cases q <;> norm_num [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read,
      sideField, KeyShape.kind] at kind
    all_goals
      simp only [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read, sideField,
        KeyShape.componentCode, Int.cast_natCast, Nat.cast_inj, Fin.val_inj] at component
      subst_vars
      simp only [reflectionScale, KeyShape.sign, frameScale]
    split <;> omega
  rw [same]

private theorem KeyShape.halfPlane_of_columns (s : KeyShape) {q : SkeletonKey}
    (kind : (KeyColumn.kind).read q = (s.kind : ℝ)) (plane : keyOnPlane q)
    (lo : s.lowerCheck ((KeyColumn.lower).read q)) : GaugeKey.KeyInHalfPlane q := by
  cases s <;> cases q <;> norm_num [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read,
    sideField, KeyShape.kind] at kind
  all_goals
    simp_all [KeyShape.lowerCheck, KeyShape.kind, keyOnPlane, GaugeKey.KeyInHalfPlane,
      KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read, sideField]

variable {n k : ℕ} {P Q : TensorTy} {shift : RowShift.Layout n}
  {l : CellCalculusRecord.FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

/-- A part names its dictionary entry and, for an omitted part, its exact omission case. -/
structure PartCode (p : TreeCandidate.Static.Plan l) where
  id : Fin p.keys
  shape : KeyShape
  omission : OmissionReason p.gaugeClasses

private def presentGuard (p : TreeCandidate.Static.Plan l) (label : ℤ × ℤ) (id : Fin p.keys)
    (imag : Bool) (j : Fin p.slaved) : Bool :=
  (p.evalCell j).isNone && (p.evalKappa j).isNone &&
    decide (p.slavedKey j = some (label,id)) && decide (p.evalImag j = imag)

def PartCode.shapeRegions (a : PartCode p) (cols : KeyColumns P) :
    List (Region P (Tests p.width)) :=
  [scalarEqual (cols .kind) (constant a.shape.kind),
   scalarEqual (cols .component) (constant a.shape.componentCode)]

private def PartCode.planeRegions (a : PartCode p) (cols : KeyColumns P) :
    List (Region P (Tests p.width)) :=
  [scalarEqual (cols .radial) (constant 0),
   scalarEqual (cols .level) (constant 0),
   if a.shape.kind = 3 then positive (cols .lower) else nonnegative (cols .lower)]

private def PartCode.omissionRegions (a : PartCode p) (cols : KeyColumns P)
    (label : ℤ × ℤ) (imag : Bool) : List (Region P (Tests p.width)) :=
  match a.omission with
  | .realLabel =>
    [guard (decide (label = 0 ∧ imag = true)), scalarEqual (cols .mode) (constant 0)]
  | .planePair =>
    [guard (decide (label.1 = 2 * label.2 ∧ 1 ≤ label.2 ∧
      ((a.shape.sign = 1 ∧ imag = true) ∨ (a.shape.sign = -1 ∧ imag = false)))),
      scalarEqual (cols .mode) (constant label.1)] ++ a.planeRegions cols
  | .planeOdd =>
    [guard (decide (label.1 = 0 ∧ a.shape.sign = -1)),
      scalarEqual (cols .mode) (constant 0)] ++ a.planeRegions cols
  | .gaugeDeleted c =>
    [guard (decide (p.gauge.labels c = label ∧ p.gauge.deleted c = a.id))]
  | .axisStream =>
    [guard (decide (a.shape = .stream)), scalarEqual (cols .lower) (constant 0)]

/-- All part metadata residuals read the listed key columns of the same parent. -/
def PartCode.regions (a : PartCode p) (cols : KeyColumns P)
    (label : ℤ × ℤ) (imag : Bool) (part : Option (Fin p.slaved)) : List (Region P (Tests p.width)) :=
  a.shapeRegions cols ++
    match part with
    | some j => [guard (presentGuard p label a.id imag j)]
    | none => a.omissionRegions cols label imag

theorem PartCode.shape_of_mem (a : PartCode p) (cols : KeyColumns P) (v : Tensor P)
    (q : SkeletonKey) (matched : cols.Matches v q)
    (pass : ∀ r ∈ a.shapeRegions cols, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    (KeyColumn.kind).read q = (a.shape.kind : ℝ) ∧
    (KeyColumn.component).read q = (a.shape.componentCode : ℝ) := by
  constructor
  · have h := scalarEqual_of_mem (cols .kind) (constant a.shape.kind) v
      (pass _ (by simp [PartCode.shapeRegions]))
    rwa [matched .kind, CellReductionCredit.constant_eval] at h
  · have h := scalarEqual_of_mem (cols .component) (constant a.shape.componentCode) v
      (pass _ (by simp [PartCode.shapeRegions]))
    rwa [matched .component, CellReductionCredit.constant_eval] at h

private theorem PartCode.plane_of_mem (a : PartCode p) (cols : KeyColumns P) (v : Tensor P)
    (q : SkeletonKey) (matched : cols.Matches v q)
    (kind : (KeyColumn.kind).read q = (a.shape.kind : ℝ))
    (pass : ∀ r ∈ a.planeRegions cols, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    keyOnPlane q ∧ GaugeKey.KeyInHalfPlane q := by
  have equal (c : KeyColumn) (h : scalarEqual (width := p.width) (cols c) (constant 0) ∈
      a.planeRegions cols) : c.read q = 0 := by
    have eq := scalarEqual_of_mem (cols c) (constant 0) v (pass _ h)
    simpa [matched c, CellReductionCredit.constant_eval] using eq
  have plane := a.shape.plane_of_columns kind (equal .radial (by simp [PartCode.planeRegions]))
    (equal .level (by simp [PartCode.planeRegions]))
  refine ⟨plane, a.shape.halfPlane_of_columns kind plane ?_⟩
  unfold KeyShape.lowerCheck
  by_cases h : a.shape.kind = 3
  · have checked := positive_of_mem (cols .lower) v (pass _ (by simp [PartCode.planeRegions, h]) 1 zero_lt_one)
    simpa [h, matched .lower] using checked
  · have checked := nonnegative_of_mem (cols .lower) v (pass _ (by simp [PartCode.planeRegions, h]))
    simpa [h, matched .lower] using checked

private theorem present_from_guard (p : TreeCandidate.Static.Plan l) (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues) (label : ℤ × ℤ)
    (id : Fin p.keys) (imag : Bool) (j : Fin p.slaved)
    (h : presentGuard p label id imag j = true) : PresentPartChecks (p.realize w D same keys) label id imag j := by
  simp only [presentGuard, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨cell, kappa⟩, key⟩, part⟩ := h
  have hp : p.evalCell j = none := Option.isNone_iff_eq_none.mp cell
  have hc : (p.realize w D same keys).evalCell j = none := by
    cases D with
    | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
        pinValues actuatorValues coercivity formCoercivity pinWeight =>
      dsimp at same
      subst mesh
      simp [TreeCandidate.Static.Plan.realize, evalCellFor, hp]
      rfl
  have hk : (p.realize w D same keys).slavedKey j = some (label,id) := key
  have hm : (p.realize w D same keys).evalImag j = imag := part
  have ha : (p.realize w D same keys).evalKappa j = none := Option.isNone_iff_eq_none.mp kappa
  apply (metadataEqualChecks_iff _).2
  intro i
  fin_cases i <;> simp [presentPartMetadata, hc, hk, hm, ha, bit, vecCoord,
    Option.isNone, Option.map, Option.getD]

set_option maxHeartbeats 650000 in
private theorem PartCode.omission_of_mem (a : PartCode p) (cols : KeyColumns P) (v : Tensor P)
    (w : Tensor Q) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues)
    (d : TreeCandidate.Tables (p.realize w D same keys)) (gauge : d.gauge = p.gauge)
    (label : ℤ × ℤ) (imag : Bool) (matched : cols.Matches v (keys.dictionary a.id))
    (kind : (KeyColumn.kind).read (keys.dictionary a.id) = (a.shape.kind : ℝ))
    (component : (KeyColumn.component).read (keys.dictionary a.id) = (a.shape.componentCode : ℝ))
    (pass : ∀ r ∈ a.omissionRegions cols label imag, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    a.omission.Checks (p.realize w D same keys) d label a.id imag := by
  let q := keys.dictionary a.id
  have guarded (b : Bool) (mem : guard (P := P) (width := p.width) b ∈ a.omissionRegions cols label imag) :
      b = true := guard_of_mem b v (pass _ mem 1 zero_lt_one)
  have equal (c : KeyColumn) (i : ℤ) (mem : scalarEqual (width := p.width) (cols c) (constant i) ∈
      a.omissionRegions cols label imag) : c.read q = (i : ℝ) := by
    have h := scalarEqual_of_mem (cols c) (constant i) v (pass _ mem)
    simpa only [matched c, CellReductionCredit.constant_eval] using h
  have plane (mem : ∀ r ∈ a.planeRegions cols, r ∈ a.omissionRegions cols label imag) :
      keyOnPlane q ∧ GaugeKey.KeyInHalfPlane q :=
    a.plane_of_mem cols v q matched kind (fun r rmem => pass r (mem r rmem))
  cases choice : a.omission with
  | realLabel =>
    have h := of_decide_eq_true (guarded (decide (label = 0 ∧ imag = true))
      (by simp [PartCode.omissionRegions, choice]))
    exact ⟨h.1, a.shape.mode_of_columns kind (equal .mode 0 (by simp [PartCode.omissionRegions, choice])), h.2⟩
  | planePair =>
    have h := of_decide_eq_true (guarded (decide (label.1 = 2 * label.2 ∧ 1 ≤ label.2 ∧
      ((a.shape.sign = 1 ∧ imag = true) ∨ (a.shape.sign = -1 ∧ imag = false))))
      (by simp [PartCode.omissionRegions, choice]))
    obtain ⟨onPlane, half⟩ := plane (by intro r h; simp [PartCode.omissionRegions, choice, h])
    have sign := a.shape.sign_of_columns kind component onPlane
    refine ⟨h.1,h.2.1,a.shape.mode_of_columns kind
      (equal .mode label.1 (by simp [PartCode.omissionRegions, choice])),?_,half⟩
    rcases h.2.2 with h | h
    · refine Or.inl ⟨?_,h.2⟩
      change GaugeKey.planeSign q = some 1
      simpa [h.1] using sign
    · refine Or.inr ⟨?_,h.2⟩
      change GaugeKey.planeSign q = some (-1)
      simpa [h.1] using sign
  | planeOdd =>
    have h := of_decide_eq_true (guarded (decide (label.1 = 0 ∧ a.shape.sign = -1))
      (by simp [PartCode.omissionRegions, choice]))
    obtain ⟨onPlane, half⟩ := plane (by intro r h; simp [PartCode.omissionRegions, choice, h])
    have sign := a.shape.sign_of_columns kind component onPlane
    refine ⟨h.1,a.shape.mode_of_columns kind (equal .mode 0 (by simp [PartCode.omissionRegions, choice])),?_,half⟩
    change GaugeKey.planeSign q = some (-1)
    simpa [h.2] using sign
  | gaugeDeleted c =>
    have h := of_decide_eq_true (guarded (decide (p.gauge.labels c = label ∧ p.gauge.deleted c = a.id))
      (by simp [PartCode.omissionRegions, choice]))
    apply (metadataEqualChecks_iff _).2
    apply (gaugePartMetadata_iff _ _ _ _ _).2
    exact ⟨(congrArg (fun g => g.labels c) gauge).trans h.1,
      (congrArg (fun g => g.deleted c) gauge).trans h.2⟩
  | axisStream =>
    have h := of_decide_eq_true (guarded (decide (a.shape = .stream)) (by simp [PartCode.omissionRegions, choice]))
    have lower := equal .lower 0 (by simp [PartCode.omissionRegions, choice])
    change streamOnAxis q
    change (KeyColumn.kind).read q = (a.shape.kind : ℝ) at kind
    have hk : (KeyColumn.kind).read q = 4 := by rw [kind,h]; norm_num [KeyShape.kind]
    change (KeyColumn.lower).read q = (0 : ℝ) at lower
    generalize q = y at hk lower ⊢
    cases y <;> norm_num [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read, sideField] at hk
    simpa [streamOnAxis, KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read] using lower

/-- Replay present or omitted parts from fixed parent views and a checked dictionary address. -/
theorem PartCode.partAtKey_of_mem (a : PartCode p) (cols : KeyColumns P) (v : Tensor P)
    (w : Tensor Q) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues)
    (d : TreeCandidate.Tables (p.realize w D same keys)) (gauge : d.gauge = p.gauge)
    (label : ℤ × ℤ) (imag : Bool) (part : Option (Fin p.slaved))
    (key : SkeletonKey) (atKey : keys.dictionary a.id = key)
    (matched : cols.Matches v (keys.dictionary a.id))
    (pass : ∀ r ∈ a.regions cols label imag part, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    PartAtKey (p.realize w D same keys) d label key imag part := by
  refine ⟨a.id,atKey,?_⟩
  obtain ⟨kind,component⟩ := a.shape_of_mem cols v _ matched (fun r hr => pass r
    (List.mem_append_left _ hr))
  cases part with
  | some j =>
    exact present_from_guard p w D same keys label a.id imag j
      (guard_of_mem _ v (pass _ (by simp [PartCode.regions]) 1 zero_lt_one))
  | none =>
    exact ⟨a.omission,a.omission_of_mem cols v w D same keys d gauge label imag matched kind component
      (fun r hr => pass r (List.mem_append_right _ hr))⟩

end
end AlpogeBuckmaster.Translation.TreeRowNative
