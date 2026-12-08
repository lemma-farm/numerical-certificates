import Certificate.TreeRowNative
import Translation.TreeCandidateStaticCompiler
import Translation.TreeRowConditions
import Translation.TreeRowReasonEvaluation
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellCoordinates (SkeletonKey keyOf)
open TreeCandidate.Program (Values read)
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeRowReason (EvaluationChoice)
noncomputable section

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k}

abbrev NativeRel (shift : RowShift.Layout n) (K : Fin n) (a : NativeVar shift K) :=
  (CellCalculusLayout.layout shift (fun _ => 0) K a.1.1).RelIndex

abbrev Parts (slaved : ℕ) := Option (Fin slaved) × Option (Fin slaved)

/-- A dictionary address can reuse its entire test family when a tile key is shared. -/
inductive TileTest (keys : ℕ)
  | packed
  | dictionary (key : Fin keys)

structure SplitCode (slaved keys : ℕ) where
  eval : EvaluationChoice
  tiles : ℕ
  degree : ℕ
  testRows : ℕ
  testPowers : ℕ
  test : Fin tiles → TileTest keys
  parts : Fin tiles → Fin (degree + 1) → Parts slaved
  flux : Fin tiles → Bool
  ends : Fin tiles → Fin 2 → Parts slaved

inductive Code (p : TreeCandidate.Static.Plan l) (K : Fin n) (a : NativeVar shift K)
  | key (eval : EvaluationChoice) (parts : Parts p.slaved)
  | split (tile : SplitCode p.slaved p.keys)
  | flux (eval : EvaluationChoice) (ends : Fin 2 → Parts p.slaved)
  | derived (count : ℕ) (relation : NativeRel shift K a ≃ Fin count)
      (rows : Finset (NativeRel shift K a))
  | normal (degree : ℕ)
  | leaf (conj : Bool) (source : NativeVar shift K) (parts : Parts p.slaved)
  | unused

/-- The static choices use the same native cell coordinates as the form and tree plans. -/
structure Plan (p : TreeCandidate.Static.Plan l) where
  rank : ∀ K, NativeVar shift K → ℕ
  reason : ∀ K (a : NativeVar shift K), Code p K a
  kappa : Fin k → Fin p.slaved
  zeta : Fin k → Fin p.free
  portDefault : Fin p.free
  ports : List (ℕ × Fin p.free × Option (Fin p.free) × Bool)

/-- Each numerical reason input is a typed view of the common parent tensor. -/
def Code.Sources {p : TreeCandidate.Static.Plan l} {K : Fin n} {a : NativeVar shift K}
    (c : Code p K a) (P : TensorTy) : Type :=
  match c with
  | .split t => SplitSources P t.tiles t.testRows t.testPowers (t.degree + 1)
  | .derived count _ _ => Values P (CVec count)
  | .normal degree => Values P (Vec (degree + 1))
  | _ => Unit

abbrev Sources {p : TreeCandidate.Static.Plan l} (z : Plan p) (P : TensorTy) :=
  ∀ K a, (z.reason K a).Sources P

/-- Zero-extend each finite polynomial table at the paper's natural-number indices. -/
def extend {A : Type} [Zero A] (f : Fin m → A) (i : ℕ) : A :=
  if h : i < m then f ⟨i,h⟩ else 0

@[simp] theorem extend_at {A : Type} [Zero A] (f : Fin m → A) (i : Fin m) :
    extend f i = f i := dite_eq_left i.isLt

private def optional {A : Type} (f : Fin m → Option A) (i : ℕ) : Option A :=
  if h : i < m then f ⟨i,h⟩ else none

private def dictionaryTest : SkeletonKey → ℕ → ℕ → ℝ
  | .velocity _ _ _ _ _ t _ _ | .gradient _ _ _ _ _ t _ _ | .pressure _ _ _ _ _ t _ => t
  | _ => fun _ _ => 0

private def testCoord (i : Fin a) (j : Fin b) (k : Fin c) : Coord [a,b,c] :=
  fun ⟨r,_⟩ => match r with
    | 0 => i
    | 1 => j
    | 2 => k

def SplitCode.decode {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
    {keys : ℕ} {P : TensorTy} (t : SplitCode slaved keys) (dictionary : Fin keys → SkeletonKey)
    (part : Fin slaved → T.Slaved) (a : ℤ × ℤ) (key : SkeletonKey)
    (m : SplitSources P t.tiles t.testRows t.testPowers (t.degree + 1)) (v : Tensor P) :
    SplitChoice T where
  evaluation := t.eval.decode a key
  tiles := t.tiles
  tlo i := read m.lower v (vecCoord i)
  thi i := read m.upper v (vecCoord i)
  ttest i := match t.test i with
    | .packed => fun d j => extend (fun d => extend (fun j => read m.test v (testCoord i d j)) j) d
    | .dictionary j => dictionaryTest (dictionary j)
  tdeg := t.degree
  coef i := extend fun j => read m.coefficient v (pairCoord i j)
  re i := optional fun j => (t.parts i j).1.map part
  im i := optional fun j => (t.parts i j).2.map part
  flux := t.flux
  fre i j := (t.ends i j).1.map part
  fim i j := (t.ends i j).2.map part

/-- Realize one instruction at the selected datum, using the same finite enumeration for relations and weights. -/
def Code.decode {p : TreeCandidate.Static.Plan l} {K : Fin n} {a : NativeVar shift K}
    (c : Code p K a) {P : TensorTy} (m : c.Sources P) (v : Tensor P)
    {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
    {L : Fin D.mesh.count} (b : CellVar D.mesh L (R.layouts L))
    (datum : NativeVar shift K ≃ CellVar D.mesh L (R.layouts L))
    (rel : NativeRel shift K a ≃ ((R.layouts L).layout b.1.1).RelIndex)
    (dictionary : Fin p.keys → SkeletonKey) (part : Fin p.slaved ≃ T.Slaved) : RowReason T L b :=
  let key := keyOf ((R.layouts L).layout b.1.1) b.2
  match c, m with
  | .key eval parts, _ =>
    .key (eval.decode b.1.1 key) ((parts.1.map part)) ((parts.2.map part))
  | .split tile, m => .split (tile.decode dictionary part b.1.1 key m v)
  | .flux eval ends, _ => .flux ⟨eval.decode b.1.1 key,
      fun j => (ends j).1.map part, fun j => (ends j).2.map part⟩
  | .derived _ relation rows, m =>
    .derived (rows.map rel.toEmbedding) (fun j => read m v (vecCoord (relation (rel.symm j))))
  | .normal degree, m => .normal (extend (fun j => read m v (vecCoord j))) degree
  | .leaf conj source parts, _ =>
    .leaf conj (datum source) ((parts.1.map part)) ((parts.2.map part))
  | .unused, _ => .unused

def Code.active {p : TreeCandidate.Static.Plan l} {K : Fin n} {a : NativeVar shift K} :
    Code p K a → Bool
  | .unused => false
  | _ => true

theorem Code.decode_active {p : TreeCandidate.Static.Plan l} {K : Fin n} {a : NativeVar shift K}
    (c : Code p K a) {P : TensorTy} (m : c.Sources P) (v : Tensor P)
    {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
    {L : Fin D.mesh.count} (b : CellVar D.mesh L (R.layouts L))
    (datum : NativeVar shift K ≃ CellVar D.mesh L (R.layouts L))
    (rel : NativeRel shift K a ≃ ((R.layouts L).layout b.1.1).RelIndex)
    (dictionary : Fin p.keys → SkeletonKey) (part : Fin p.slaved ≃ T.Slaved) :
    ¬ (c.decode m v b datum rel dictionary part).IsUnused ↔ c.active = true := by
  cases c <;> simp only [Code.decode, Code.active, RowReason.IsUnused, not_false_eq_true, not_true_eq_false,
    Bool.false_eq_true]

variable (l) (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh)

abbrev nativeCell (K : Fin D.mesh.count) : Fin n :=
  K.cast (congrArg CellMesh.count same).symm

abbrev PaperVar (K : Fin D.mesh.count) :=
  CellVar D.mesh K ((l.decodeWithPins w D same).layouts K)

private theorem datumType_eq (K : Fin D.mesh.count) :
    PaperVar l w D same K = NativeVar shift (nativeCell l w D same K) := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    exact l.toLayout.cellVar_eq w K

/-- Recover the packed datum from a paper datum, preserving its cell and resolved label. -/
def datumEquiv (K : Fin D.mesh.count) :
    PaperVar l w D same K ≃ NativeVar shift (nativeCell l w D same K) :=
  Equiv.cast (datumType_eq l w D same K)

private theorem sigma_cast_fst {α : Type} {f g : α → Type} (eq : f = g) (b : Sigma f) :
    (cast (congrArg Sigma eq) b).1 = b.1 := by
  subst g
  rfl

set_option maxHeartbeats 600000 in
theorem datum_label (K : Fin D.mesh.count) (b : PaperVar l w D same K) :
    (datumEquiv l w D same K b).1.1 = b.1.1 := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    let H := (l.toLayout.mesh w).resolved K
    let f : H → Type := fun ι => (CellCalculusLayout.layout shift (l.toLayout.rowData w) K ι.1).Datum
    let g : H → Type := fun ι => (CellCalculusLayout.layout shift (fun _ => 0) K ι.1).Datum
    have eq : f = g := by
      funext ι
      simp only [f, g, Breakdown.CellCert.CellFormula.CellLayout.Datum, CellCalculusLayout.layout,
        CellCalculusLayout.modeLayout, CellCalculusLayout.mesh, CellMesh.decodeMesh]
    exact congrArg Subtype.val (sigma_cast_fst eq (show Sigma f from b))

private theorem layout_eq (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    ((l.decodeWithPins w D same).layouts K).layout ι =
      CellCalculusLayout.layout shift (l.toLayout.rowData w) (nativeCell l w D same K) ι :=
  congrArg (fun m : CellModeLayouts => m.layout ι)
    ((l.fields w D same).toPaper_at (l.withCharges w D same) same K).1

/-- Derived-row coefficients use the finite relation axis of the same resolved label. -/
def relationEquiv (K : Fin D.mesh.count) (b : PaperVar l w D same K) :
    NativeRel shift (nativeCell l w D same K) (datumEquiv l w D same K b) ≃
      (((l.decodeWithPins w D same).layouts K).layout b.1.1).RelIndex := by
  apply Equiv.cast
  unfold NativeRel
  rw [datum_label l w D same, layout_eq l w D same]
  simp only [Breakdown.CellCert.CellFormula.CellLayout.RelIndex, CellCalculusLayout.layout,
    CellCalculusLayout.modeLayout, CellCalculusLayout.mesh, CellMesh.decodeMesh]

variable {l} {p : TreeCandidate.Static.Plan l} (z : Plan p)

/-- Decode row reasons, ranks, and ports for the exact layout used by the static tree. -/
def Plan.decode {P : TensorTy} (m : Sources z P) (v : Tensor P)
    (keys : p.KeyValues) (d : TreeCandidate.Tables (p.realize w D same keys)) :
    TreeRowConditions.RowLayout (p.realize w D same keys) d where
  rank K b := z.rank (nativeCell l w D same K) (datumEquiv l w D same K b)
  reason K b :=
    let K' := nativeCell l w D same K
    let a := datumEquiv l w D same K b
    (z.reason K' a).decode (m K' a) v b (datumEquiv l w D same K).symm
      (relationEquiv l w D same K b) keys.dictionary (Equiv.refl _)
  kappa := z.kappa
  zeta := z.zeta
  portDefault := z.portDefault
  ports := z.ports

/-- Read the cell, signed tree, and reason data on one parent payload. -/
def Plan.decodePacked {P : TensorTy} (cell : Values P Q) (tree : Values P p.Data)
    (m : Sources z P) (v : Tensor P) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh (read cell v) = D.mesh) (keys : p.KeyValues) :
    let s := p.realize (read cell v) D same keys
    let c := p.codes (read cell v) D same keys
    TreeRowConditions.RowLayout s (TreeCandidate.Packed.tables s c (read tree v)) :=
  z.decode (read cell v) D same m v keys
    (TreeCandidate.Packed.tables _ (p.codes (read cell v) D same keys) (read tree v))

end
end AlpogeBuckmaster.Translation.TreeRowNative
