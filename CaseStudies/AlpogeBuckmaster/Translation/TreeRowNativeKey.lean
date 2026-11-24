import Translation.TreeRowNativePartChecks

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellCoordinates (SkeletonKey keyOf)
open TreeCandidate.Program
open TreeCandidate.Static (KeyColumn CanonicalKey canonicalKey_ext)
open CellReductionCredit (constant scalarAt)
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeRowReason (EvaluationChoice PlaneChecks TileJoinChecks planeLevel_zero tileJoin_eval)
open private sideField from Translation.TreeRowReasonDictionary
noncomputable section

variable {n k : ℕ} {P Q : TensorTy} {shift : RowShift.Layout n}
  {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

private def keyColumns : List KeyColumn := [.kind,.mode,.radial,.level,.lower,.upper,.component,.degree]

private theorem mem_keyColumns (c : KeyColumn) : c ∈ keyColumns := by cases c <;> simp [keyColumns]

private def relabelColumns (cols : KeyColumns P) (shape : KeyShape) (m : ℤ) : KeyColumns P
  | .mode => constant (if shape.kind = 4 then 0 else m)
  | c => cols c

private theorem canonical_relabel (q : SkeletonKey) (m : ℤ) (h : CanonicalKey q) :
    CanonicalKey (keyWithMode m q) := by cases q <;> exact h

private theorem relabelMatches (cols : KeyColumns P) (v : Tensor P) (q : SkeletonKey)
    (shape : KeyShape) (m : ℤ) (h : cols.Matches v q)
    (kind : (KeyColumn.kind).read q = (shape.kind : ℝ)) :
    (relabelColumns cols shape m).Matches v (keyWithMode m q) := by
  have hp := shape.public_of_kind kind
  intro c
  by_cases mode : c = .mode
  · subst c
    rw [relabelColumns, CellReductionCredit.constant_eval]
    cases q <;> simp only [keyWithMode, KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read,
      sideField] at kind ⊢
    all_goals try exact (hp rfl).elim
    all_goals norm_cast at kind
    all_goals simp [← kind]
  · have source : relabelColumns cols shape m c = cols c := by
      cases c <;> first | rfl | exact (mode rfl).elim
    rw [source, h c]
    cases c <;> cases q <;> first | rfl | exact (mode rfl).elim

private def reflected : EvaluationChoice → Bool
  | .reflected | .reflectedConjugate => true
  | _ => false

private def modeLabel (choice : EvaluationChoice) (label : ℤ × ℤ) : ℤ × ℤ :=
  (choice.decode label .private_).label

private def conjugated (choice : EvaluationChoice) : Bool :=
  (choice.decode 0 .private_).conj

private def keyIndexRegions (a : KeyColumns P) (b : KeyColumns P) : List (Region P (Tests width)) :=
  keyColumns.map fun c => scalarEqual (a c) (b c)

private def keyPlaneRegions (choice : EvaluationChoice) (src : KeyColumns P) :
    List (Region P (Tests width)) :=
  if reflected choice then [scalarEqual (src .radial) (constant 0), scalarEqual (src .level) (constant 0)] else []

/-- The chosen evaluation, two parts and the signed vector all use the same finite key sources. -/
def keyRegions (p : TreeCandidate.Static.Plan l) (tree : Values P p.Data)
    (K : Fin n) (a : NativeVar shift K) (choice : EvaluationChoice) (parts : Parts p.slaved)
    (addresses : PartCode p × PartCode p) (src : KeyColumns P) (dict : Fin p.keys → KeyColumns P) :
    List (Region P (Tests p.width)) :=
  let label := modeLabel choice a.1.1
  let wanted := relabelColumns src addresses.1.shape label.1
  let scale := if reflected choice then addresses.1.shape.sign else 1
  addresses.1.shapeRegions src ++ keyPlaneRegions choice src ++
    keyIndexRegions (dict addresses.1.id) wanted ++ keyIndexRegions (dict addresses.2.id) wanted ++
    addresses.1.regions (dict addresses.1.id) label false parts.1 ++ addresses.2.regions (dict addresses.2.id) label true parts.2 ++
    [compareRow (packedRow p tree K a) (partRow P p.slaved (conjugated choice) parts.1 parts.2 scale)]

private theorem keyEqual_of_mem (a b : KeyColumns P) (p₁ p₂ : SkeletonKey) (v : Tensor P)
    (h₁ : a.Matches v p₁) (h₂ : b.Matches v p₂) (c₁ : CanonicalKey p₁) (c₂ : CanonicalKey p₂)
    (pass : ∀ r ∈ keyIndexRegions (width := width) a b, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    p₁ = p₂ := by
  apply canonicalKey_ext c₁ c₂
  intro c
  have r := scalarEqual_of_mem (a c) (b c) v
    (pass _ (List.mem_map.mpr ⟨c, mem_keyColumns c, rfl⟩))
  exact (h₁ c).symm.trans (r.trans (h₂ c))

private theorem keyEval_label (choice : EvaluationChoice) (ι : ℤ × ℤ) (q : SkeletonKey) :
    (choice.decode ι q).label = modeLabel choice ι := by cases choice <;> rfl

private theorem keyEval_conj (choice : EvaluationChoice) (ι : ℤ × ℤ) (q : SkeletonKey) :
    (choice.decode ι q).conj = conjugated choice := by cases choice <;> rfl

set_option maxHeartbeats 650000 in
/-- Replay a key branch from finite regions and the exact packed row and key column interpretations. -/
theorem keyChecks_of_mem (p : TreeCandidate.Static.Plan l) (tree : Values P p.Data) (v : Tensor P)
    (w : Tensor Q) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues)
    (d : TreeCandidate.Tables (p.realize w D same keys)) (gauge : d.gauge = p.gauge)
    (rows : TreeRowConditions.RowLayout (p.realize w D same keys) d)
    (K : Fin D.mesh.count) (b : PaperVar l w D same K)
    (choice : EvaluationChoice) (parts : Parts p.slaved) (addresses : PartCode p × PartCode p)
    (src : KeyColumns P) (dict : Fin p.keys → KeyColumns P)
    (matched : src.Matches v (keyOf (((l.decodeWithPins w D same).layouts K).layout b.1.1) b.2))
    (canonical : CanonicalKey (keyOf (((l.decodeWithPins w D same).layouts K).layout b.1.1) b.2))
    (dictMatched : ∀ i, (dict i).Matches v (keys.dictionary i))
    (dictCanonical : ∀ i, CanonicalKey (keys.dictionary i))
    (rowLink : ∀ j : Fin p.slaved,
      (TreeRowConditions.decodeRows _ d rows).rowVec K b j =
      read (packedRow p tree (nativeCell l w D same K) (datumEquiv l w D same K b)) v (pairCoord (0 : Fin 1) j))
    (pass : ∀ r ∈ keyRegions p tree (nativeCell l w D same K) (datumEquiv l w D same K b)
      choice parts addresses src dict, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    TreeRowConditions.KeyChecks (TreeRowConditions.decodeRows _ d rows) K b
      (choice.decode b.1.1 (keyOf (((l.decodeWithPins w D same).layouts K).layout b.1.1) b.2))
      parts.1 parts.2 := by
  let q := keyOf (((l.decodeWithPins w D same).layouts K).layout b.1.1) b.2
  let K' := nativeCell l w D same K
  let a := datumEquiv l w D same K b
  let label := modeLabel choice a.1.1
  let wanted := relabelColumns src addresses.1.shape label.1
  have hLabel : (choice.decode b.1.1 q).label = label := by
    exact (keyEval_label choice b.1.1 q).trans (congrArg (modeLabel choice) (datum_label l w D same K b).symm)
  have ⟨kind,component⟩ := addresses.1.shape_of_mem src v q matched (fun r hr =>
    pass r (by simp [keyRegions, hr]))
  have wantedMatch : wanted.Matches v (keyWithMode label.1 q) :=
    relabelMatches src v q addresses.1.shape label.1 matched kind
  have wantedCanonical := canonical_relabel q label.1 canonical
  have keyed (i : Fin p.keys) (mem : ∀ r ∈ keyIndexRegions (width := p.width) (dict i) wanted,
      r ∈ keyRegions p tree K' a choice parts addresses src dict) :
      keys.dictionary i = keyWithMode label.1 q :=
    keyEqual_of_mem (dict i) wanted _ _ v (dictMatched i) wantedMatch (dictCanonical i)
      wantedCanonical (fun r hr => pass r (mem r hr))
  have realKey : keys.dictionary addresses.1.id = keyWithMode label.1 q :=
    keyed addresses.1.id (by intro r hr; simp [keyRegions, K', a, label, wanted, hr])
  have imagKey : keys.dictionary addresses.2.id = keyWithMode label.1 q :=
    keyed addresses.2.id (by intro r hr; simp [keyRegions, K', a, label, wanted, hr])
  have realPart := addresses.1.partAtKey_of_mem (dict addresses.1.id) v w D same keys d gauge label false
    parts.1 _ realKey (dictMatched _) (fun r hr => pass r (by simp [keyRegions, a, label, hr]))
  have imagPart := addresses.2.partAtKey_of_mem (dict addresses.2.id) v w D same keys d gauge label true
    parts.2 _ imagKey (dictMatched _) (fun r hr => pass r (by simp [keyRegions, a, label, hr]))
  have plane (h : reflected choice = true) : keyOnPlane q := by
    have checked (c : KeyColumn) (mem : scalarEqual (width := p.width) (src c) (constant 0) ∈
        keyPlaneRegions choice src) : c.read q = 0 := by
      have eq := scalarEqual_of_mem (src c) (constant 0) v (pass _ (by simp [keyRegions, mem]))
      simpa only [matched c, CellReductionCredit.constant_eval, Int.cast_zero] using eq
    exact addresses.1.shape.plane_of_columns kind (checked .radial (by simp [keyPlaneRegions,h]))
      (checked .level (by simp [keyPlaneRegions,h]))
  have evaluation := evaluationChecks choice b.1.1 q (by
    cases choice <;> try trivial
    all_goals
      refine ⟨0, (planeLevel_zero q).2 (plane rfl), ?_⟩
      intro ε hp
      simpa [tileJoin_eval] using hp)
  let scale : ℤ := if reflected choice then addresses.1.shape.sign else 1
  have sign : (choice.decode b.1.1 q).sign = (scale : ℝ) := by
    have refl (h : reflected choice = true) : keyFlipSign q = (addresses.1.shape.sign : ℝ) := by
      have hsign := addresses.1.shape.sign_of_columns kind component (plane h)
      have exactPhase := planeSign_of_onPlane q (plane h)
      rw [reflectionScale_eq] at exactPhase
      exact Option.some.inj (exactPhase.symm.trans hsign)
    cases choice <;> simp [EvaluationChoice.decode, scale, reflected] <;> exact refl rfl
  refine ⟨addresses.1.shape.public_of_kind kind,evaluation.isKeyEvaluation,?_,?_,?_⟩
  · rw [hLabel]
    exact realPart.partBound
  · rw [hLabel]
    exact imagPart.partBound
  · apply vectorPasses_of_equal
    funext j
    have c := compareRow_at (packedRow p tree K' a)
      (partRow P p.slaved (conjugated choice) parts.1 parts.2 scale) v
      (pass _ (by simp [keyRegions, K', a, scale])) j
    have eq := (rowLink j).trans (c.trans (scaledPartRow_at _ _ _ _ _ _))
    rw [Pi.smul_apply, smul_eq_mul, sign, keyEval_conj]
    push_cast
    exact eq

end
end AlpogeBuckmaster.Translation.TreeRowNative
