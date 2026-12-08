import Translation.TreeRowNativeReasonData
import Translation.TreeRowNativeSplitTables
import Translation.TreeRowNativeSplitVector
import Translation.TreeRowNativeSplitGauge
import Translation.TreeRowNativeKey
import Translation.TreeRowNativeRead

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode ComplexNode EnergyLeaf Breakdown.CertCell CellCalculus Assembly TreeRowReason
open Breakdown.CellCert.CellCoordinates (SkeletonKey keyOf)
open Breakdown.CellCert.CellFormula
open TreeCandidate.Program TreeCandidate.Static CellReductionCredit
open CellCalculusRecord (FiniteLayout NativeVar)
open private keyInterval keyInterval_at from Translation.TreeRowNativeSplitTables
open private widthRegion width_of_mem from Translation.TreeRowNativeSplitGeometry
open private vectorAt vectorAt_eval from Translation.CellReductionCreditCover
open private matrixAt matrixAt_eval from Translation.CellReductionCreditDatum
open private guard from Translation.TreeCandidateGaugeProgram
open private guard_of_mem from Translation.TreeRowNativePartChecks
open private modeLabel conjugated reflected keyPlaneRegions keyEval_label keyEval_conj from Translation.TreeRowNativeKey
open private endRadius endHeight from Translation.TreeRowNativeFluxEndpoints
open private dictionaryTest from Translation.TreeRowNative
open private sideField from Translation.TreeRowReasonDictionary

noncomputable section

set_option hygiene false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 1100000

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}
  {K : Fin n} {a : NativeVar shift K} {t : SplitCode p.slaved p.keys}

variable (f : SplitPlan p P K a t) (cols : Fin p.keys → KeyColumns P)
  (src : SplitSources P t.tiles t.testRows t.testPowers (t.degree + 1))

private def SplitPlan.coefficient (i : Fin p.keys) : ℕ → ℕ → ScalarMap P :=
  dictionaryCoefficient (f.testBasis i)

private def SplitPlan.sign : ScalarMap P :=
  constant (if reflected t.eval then f.shape.sign else 1)

private def splitPartIndex (t : SplitCode slaved keys) (i : Fin t.tiles) (d : Fin (t.degree + 1)) (imag : Bool) :
    Option (Fin slaved) :=
  if imag then (t.parts i d).2 else (t.parts i d).1

private def splitEndIndex (t : SplitCode slaved keys) (i : Fin t.tiles) (e : Fin 2) (imag : Bool) :
    Option (Fin slaved) :=
  if imag then (t.ends i e).2 else (t.ends i e).1

private def SplitPlan.tileKeyChecks (label : ℤ × ℤ) (i : Fin t.tiles) (d : ℕ) (target : Fin p.keys) :
    List (Region P (Tests p.width)) :=
  tileKeyRegions (cols f.origin) (cols target) (cols (f.testKey i))
    (vectorAt src.lower i) (vectorAt src.upper i) label.1 d

private def SplitPlan.partChecks (label : ℤ × ℤ) (i : Fin t.tiles)
    (d : Fin (t.degree + 1)) (imag : Bool) : List (Region P (Tests p.width)) :=
  let address := f.part i d imag
  f.tileKeyChecks cols src label i d address.id ++ address.regions (cols address.id) label imag (splitPartIndex t i d imag)

private def SplitPlan.terms (label : ℤ × ℤ) (i : Fin t.tiles) (d : Fin (t.degree + 1)) :
    List (Region P (Tests p.width)) :=
  (if f.used i d then
    f.tileKeyChecks cols src label i d (f.retained i d) ++ retainedRegions p label (f.retained i d)
  else [scalarEqual (matrixAt src.coefficient i d) (constant 0)]) ++
  (if (f.used i d && !(t.flux i && decide (d.val = 0))) ||
      (t.flux i && !f.radial && decide (d.val = 1))
    then f.partChecks cols src label i d false ++ f.partChecks cols src label i d true else [])

private def SplitPlan.face : TensorMap [P] [R0,R0,R0,R0] :=
  collect (.cons (cols f.origin .level) (.cons (constant 0)
    (.cons (cols f.origin .lower) (.cons (cols f.origin .upper) .nil))))

private def SplitPlan.endChecks (label : ℤ × ℤ) (i : Fin t.tiles) (e : Fin 2) (imag : Bool) :
    List (Region P (Tests p.width)) :=
  let address := f.endpoint i e imag
  let face := tileFaceView (f.face cols) src i
  streamRegions (cols address.id) face f.radial e ++
    address.regions (cols address.id) label imag (splitEndIndex t i e imag)

private def SplitPlan.fluxChecks (label : ℤ × ℤ) (i : Fin t.tiles) :
    List (Region P (Tests p.width)) :=
  if t.flux i then
    [guard (decide (f.shape = .velocity (if f.radial then 0 else 2) ∧ reflected t.eval = false)),
      guard (f.radial || decide (1 < t.degree + 1)),
      scalarEqual (cols f.origin .mode) (constant 0),
      fromKernel (ss := [[]])
        (static (if f.radial then cols f.origin .level else f.coefficient (f.testKey i) 1 0))
        tileSquare] ++
      (List.finRange 2).flatMap (fun e => f.endChecks cols src label i e false ++
        f.endChecks cols src label i e true)
  else []

/-- The finite split check couples geometric joins, key addresses, polynomial identities and the packed row. -/
def SplitPlan.regions (tree : Values P p.Data) :
    List (Region P (Tests p.width)) :=
  let orig := cols f.origin
  let label := modeLabel t.eval a.1.1
  [guard (decide (f.shape.kind = 0 ∨ f.shape.kind = 1 ∨ f.shape.kind = 2)),
    scalarEqual (orig .radial) (constant (if f.radial then 1 else 0)),
    scalarEqual (orig .degree) (constant f.degree.val),
    compareRow (packedRow p tree K a)
      (splitVector t src f.coefficient f.radial (orig .level) (conjugated t.eval) f.sign)] ++
  (⟨f.origin, f.shape, .realLabel⟩ : PartCode p).shapeRegions orig ++
  keyPlaneRegions t.eval orig ++ retainedRegions p a.1.1 f.origin ++
  dictionaryBasisRegions orig f.basis ++ splitGeometryRegions src (orig .lower) (orig .upper) ++
  (List.finRange t.tiles).flatMap fun i =>
    [scalarEqual (cols (f.testKey i) .kind) (orig .kind)] ++
    dictionaryBasisRegions (cols (f.testKey i)) (f.testBasis (f.testKey i)) ++
    [splitPolynomialRegion t src f.coefficient f.basis f.degree i] ++
    (List.finRange (t.degree+1)).flatMap (f.terms cols src label i) ++ f.fluxChecks cols src label i

private theorem sideColumns (q : SkeletonKey) (canonical : CanonicalKey q) (radial : Bool) (degree : ℕ)
    (kind : KeyColumn.kind.read q = 0 ∨ KeyColumn.kind.read q = 1 ∨ KeyColumn.kind.read q = 2)
    (r : KeyColumn.radial.read q = if radial then 1 else 0)
    (d : KeyColumn.degree.read q = degree) :
    sideKeyGeom q = some (radial, KeyColumn.level.read q, KeyColumn.lower.read q, KeyColumn.upper.read q,
      CellCalculusLayout.intervalCoef (KeyColumn.lower.read q) (KeyColumn.upper.read q), degree) := by
  cases q <;> simp only [KeyColumn.read, KeyColumn.field, KeyField.read, sideField] at kind r d ⊢
  all_goals norm_num at kind
  all_goals
    have same (b : Bool) (h : (if b then (1 : ℝ) else 0) = if radial then 1 else 0) :
        b = radial := by cases b <;> cases radial <;> simp_all
    have hr := same _ r
    have hd := Nat.cast_inj.mp d
    simp only [sideKeyGeom, CanonicalKey] at canonical ⊢
    rw [hr, hd, canonical]

private theorem side_of_kind (q : SkeletonKey)
    (h : KeyColumn.kind.read q = 0 ∨ KeyColumn.kind.read q = 1 ∨ KeyColumn.kind.read q = 2) :
    sideKeyGeom q ≠ none := by
  cases q <;> simp [KeyColumn.read, KeyColumn.field, KeyField.read, sideField, sideKeyGeom] at h ⊢

private theorem SplitPlan.basisSound (basis : Values P (BasisCoefficients q))
    (key : SkeletonKey) (cols : KeyColumns P) (v : Tensor P) (matched : cols.Matches v key)
    (pass : ∀ r ∈ dictionaryBasisRegions (width := width) cols basis, ∀ ε > 0,
      r.Mem v (tests (fun _ => 0) ε)) :
    KeyColumn.lower.read key < KeyColumn.upper.read key ∧
      CellBasis.Checked (read basis v) 0 (KeyColumn.lower.read key) (KeyColumn.upper.read key) := by
  have h := width_of_mem (cols .lower) (cols .upper) v 1 (pass _ List.mem_cons_self 1 zero_lt_one)
  have checked := faceBasis_of_passes (keyInterval cols) basis v (fun r hr => pass _ (List.mem_cons_of_mem _ hr))
  rw [keyInterval_at cols v 2, keyInterval_at cols v 3] at checked
  refine ⟨?_, ?_⟩
  · simpa only [tileWidth_eval, sub_pos, matched .lower, matched .upper] using h
  · change CellBasis.Checked _ 0 (scalarAt (cols .lower) v) (scalarAt (cols .upper) v) at checked
    simpa only [matched .lower, matched .upper] using checked

variable (tree : Values P p.Data) (v : Tensor P) (w : Tensor Q)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues)
local notation "S₀" => p.realize w D same keys
local notation "R₀" => TreeCandidate.Packed.tables S₀ (p.codes w D same keys) (read tree v)
local notation "κ₀" => keys.dictionary f.origin
local notation "O₀" => cols f.origin
local notation "ι₀" => modeLabel t.eval a.1.1
local notation "E₀" => t.decode (T := TreeCandidate.decode S₀ R₀) keys.dictionary (Equiv.refl _) a.1.1 κ₀ src v

variable (keyRead : ∀ i, (cols i).Matches v (keys.dictionary i))
    (keyCanonical : ∀ i, CanonicalKey (keys.dictionary i))
    (pass : ∀ r ∈ f.regions cols src tree, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε))

private theorem SplitPlan.tile_mem (i : Fin t.tiles) (r : Region P (Tests p.width))
    (h : r ∈ [scalarEqual (cols (f.testKey i) .kind) (O₀ .kind)] ++
      dictionaryBasisRegions (cols (f.testKey i)) (f.testBasis (f.testKey i)) ++
      [splitPolynomialRegion t src f.coefficient f.basis f.degree i] ++
      (List.finRange (t.degree+1)).flatMap (f.terms cols src ι₀ i) ++ f.fluxChecks cols src ι₀ i) :
    r ∈ f.regions cols src tree := by
  have hi : r ∈ (List.finRange t.tiles).flatMap (fun j =>
      [scalarEqual (cols (f.testKey j) .kind) (O₀ .kind)] ++
      dictionaryBasisRegions (cols (f.testKey j)) (f.testBasis (f.testKey j)) ++
      [splitPolynomialRegion t src f.coefficient f.basis f.degree j] ++
      (List.finRange (t.degree+1)).flatMap (f.terms cols src ι₀ j) ++ f.fluxChecks cols src ι₀ j) :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange _,h⟩
  simp only [SplitPlan.regions,List.mem_append,hi,or_true]

include keyRead pass in
private theorem SplitPlan.kind_of_passes :
    KeyColumn.kind.read κ₀ = 0 ∨ KeyColumn.kind.read κ₀ = 1 ∨ KeyColumn.kind.read κ₀ = 2 := by
  have kind := ((⟨f.origin, f.shape, .realLabel⟩ : PartCode p).shape_of_mem O₀ v κ₀
    (keyRead f.origin) (fun r hr => pass r (by simp [SplitPlan.regions, hr]))).1
  have h := guard_of_mem (decide (f.shape.kind = 0 ∨ f.shape.kind = 1 ∨ f.shape.kind = 2)) v
    (pass _ (by simp [SplitPlan.regions]) 1 zero_lt_one)
  rw [kind]
  exact_mod_cast (of_decide_eq_true h)

include keyRead keyCanonical pass in
private theorem SplitPlan.side_of_passes :
    sideKeyGeom κ₀ = some (f.radial, KeyColumn.level.read κ₀, KeyColumn.lower.read κ₀, KeyColumn.upper.read κ₀,
      CellCalculusLayout.intervalCoef (KeyColumn.lower.read κ₀) (KeyColumn.upper.read κ₀), f.degree.val) := by
  apply sideColumns κ₀ (keyCanonical f.origin) f.radial f.degree (f.kind_of_passes cols src tree v keys keyRead pass)
  · have h := scalarEqual_of_mem (O₀ .radial) (constant (if f.radial then 1 else 0)) v
      (pass _ (by simp [SplitPlan.regions]))
    rw [keyRead f.origin _,constant_eval] at h
    cases hr : f.radial <;> simpa [hr] using h
  · have h := scalarEqual_of_mem (O₀ .degree) (constant f.degree.val) v
      (pass _ (by simp [SplitPlan.regions]))
    simpa only [keyRead f.origin _,constant_eval, Int.cast_natCast] using h

include keyRead pass in
private theorem SplitPlan.evaluation_of_passes :
    IsKeyEvaluation a.1.1 κ₀ (t.eval.decode a.1.1 κ₀) ∧
      (t.eval.decode a.1.1 κ₀).sign = scalarAt f.sign v := by
  let shape := (⟨f.origin, f.shape, .realLabel⟩ : PartCode p)
  obtain ⟨kind,component⟩ := shape.shape_of_mem O₀ v κ₀ (keyRead f.origin)
    (fun r hr => pass r (by simp [SplitPlan.regions, shape, hr]))
  have plane (h : reflected t.eval = true) : keyOnPlane κ₀ := by
    have checked (c : KeyColumn) (hr : scalarEqual (width := p.width) (O₀ c) (constant 0) ∈
        keyPlaneRegions t.eval O₀) : c.read κ₀ = 0 := by
      have eq := scalarEqual_of_mem (O₀ c) (constant 0) v (pass _ (by simp [SplitPlan.regions, hr]))
      simpa only [keyRead f.origin c, constant_eval, Int.cast_zero] using eq
    exact f.shape.plane_of_columns kind (checked .radial (by simp [keyPlaneRegions,h]))
      (checked .level (by simp [keyPlaneRegions,h]))
  have pe : match t.eval with
      | .direct | .conjugate => True
      | .reflected | .reflectedConjugate => PlaneChecks κ₀ := by
    cases he : t.eval <;> try trivial
    all_goals
      refine ⟨0,(planeLevel_zero κ₀).2 (plane (by simp [reflected, he])),?_⟩
      intro ε hp
      simpa [tileJoin_eval] using hp
  have ev := evaluationChecks t.eval a.1.1 κ₀ pe
  refine ⟨ev.isKeyEvaluation,?_⟩
  rw [SplitPlan.sign, constant_eval]
  by_cases he : reflected t.eval
  · rw [ite_eq_left he]
    have h := f.shape.sign_of_columns kind component (plane he)
    rw [planeSign_of_onPlane κ₀ (plane he), Option.some.injEq] at h
    have hs : keyFlipSign κ₀ = (f.shape.sign : ℝ) := (reflectionScale_eq κ₀).symm.trans h
    cases opt : t.eval <;> simp [opt, reflected] at he
    all_goals simpa [opt, EvaluationChoice.decode] using hs
  · rw [ite_eq_right (by simpa using he)]
    cases opt : t.eval <;> simp [opt, reflected] at he
    all_goals simp [EvaluationChoice.decode]

include keyRead keyCanonical pass in
private theorem SplitPlan.dictionary_of_passes (i : Fin t.tiles) (j : Fin p.keys) (d q : ℕ)
    (h : t.test i = .dictionary j) (hd : d ≤ f.testDegree) (hq : q ≤ f.testDegree) :
    scalarAt (f.coefficient j d q) v = dictionaryTest (keys.dictionary j) d q := by
  have addr : j = f.testKey i := TileTest.dictionary.inj (h.symm.trans (f.testAddress i))
  subst j
  have ck := scalarEqual_of_mem (cols (f.testKey i) .kind) (O₀ .kind) v
    (pass _ (f.tile_mem cols src tree i _ (by simp)))
  rw [keyRead (f.testKey i) _,keyRead f.origin _] at ck
  apply dictionaryCoefficient_of_passes _ _ v _ (keyRead _) (keyCanonical _)
  · apply side_of_kind
    rw [ck]
    exact f.kind_of_passes cols src tree v keys keyRead pass
  · intro r hr
    exact pass r (f.tile_mem cols src tree i r (by simp [hr]))
  · omega
  · omega

include keyRead keyCanonical pass in
private theorem SplitPlan.tileKey_of_passes (i : Fin t.tiles) (d : ℕ) (j : Fin p.keys)
    (h : ∀ r ∈ f.tileKeyChecks cols src ι₀ i d j, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    keys.dictionary j = splitTileKey (E₀) κ₀ i d := by
  have z := tileKey_of_regions O₀ (cols j) (cols (f.testKey i))
    (vectorAt src.lower i) (vectorAt src.upper i) ι₀.1 d v κ₀ (keys.dictionary j)
    (keys.dictionary (f.testKey i)) (keyRead _) (keyRead _) (keyRead _)
    (side_of_kind κ₀ (f.kind_of_passes cols src tree v keys keyRead pass))
    (keyCanonical _) (keyCanonical _) h
  rw [vectorAt_eval, vectorAt_eval] at z
  simpa only [splitTileKey, SplitCode.decode, f.testAddress i, keyEval_label,
    CellCalculusRecord.project, TreeCandidate.Program.read] using z

include keyRead keyCanonical pass in
private theorem SplitPlan.part_of_passes (i : Fin t.tiles) (d : Fin (t.degree+1)) (imag : Bool)
    (h : ∀ r ∈ f.partChecks cols src ι₀ i d imag, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    PartBound (TreeCandidate.decode S₀ R₀) ι₀ (splitTileKey (E₀) κ₀ i d)
      imag (splitPartIndex t i d imag) := by
  let address := f.part i d imag
  exact (address.partAtKey_of_mem (cols address.id) v w D same keys R₀ rfl ι₀ imag (splitPartIndex t i d imag) _
    (f.tileKey_of_passes cols src tree v w D same keys keyRead keyCanonical pass i d address.id
      (fun r hr => h r (List.mem_append_left _ hr)))
    (keyRead _) (fun r hr => h r (List.mem_append_right _ hr))).partBound

include keyRead keyCanonical pass in
private theorem SplitPlan.tile_parts (i : Fin t.tiles) (d : Fin (t.degree+1))
    (active : ((f.used i d && !(t.flux i && decide (d.val = 0))) ||
      (t.flux i && !f.radial && decide (d.val = 1))) = true) (imag : Bool) :
    PartBound (TreeCandidate.decode S₀ R₀) ι₀ (splitTileKey (E₀) κ₀ i d)
      imag (splitPartIndex t i d imag) := by
  apply f.part_of_passes cols src tree v w D same keys keyRead keyCanonical pass
  intro r hr
  apply pass r (f.tile_mem cols src tree i r ?_)
  have hm : r ∈ f.terms cols src ι₀ i d := by
    apply List.mem_append_right
    rw [ite_eq_left active]
    cases imag
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ hr
  have hterm : r ∈ (List.finRange (t.degree+1)).flatMap (f.terms cols src ι₀ i) :=
    List.mem_flatMap.mpr ⟨d,List.mem_finRange _,hm⟩
  simp [hterm]

include keyRead keyCanonical pass in
private theorem SplitPlan.checked_parts (i : Fin t.tiles) (d : Fin (t.degree+1))
    (active : ((f.used i d && !(t.flux i && decide (d.val = 0))) ||
      (t.flux i && !f.radial && decide (d.val = 1))) = true) :
    PartBound (TreeCandidate.decode S₀ R₀) ι₀ (splitTileKey (E₀) κ₀ i d)
      false ((E₀).re i d) ∧
    PartBound (TreeCandidate.decode S₀ R₀) ι₀ (splitTileKey (E₀) κ₀ i d)
      true ((E₀).im i d) := by
  have parts (imag : Bool) := f.tile_parts cols src tree v w D same keys keyRead keyCanonical pass i d active imag
  have re : (E₀).re i d = (t.parts i d).1 := by
    change (if h : d.val < t.degree+1 then (t.parts i ⟨d.val,h⟩).1.map id else none) = _
    simp [d.isLt]
  have im : (E₀).im i d = (t.parts i d).2 := by
    change (if h : d.val < t.degree+1 then (t.parts i ⟨d.val,h⟩).2.map id else none) = _
    simp [d.isLt]
  rw [re, im]
  exact ⟨parts false,parts true⟩

include keyRead in
private theorem SplitPlan.end_of_passes (i : Fin t.tiles) (e : Fin 2) (imag : Bool)
    (h : ∀ r ∈ f.endChecks cols src ι₀ i e imag, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    PartBound (TreeCandidate.decode S₀ R₀) ι₀
      (.stream (streamEnds (RowEntry.tileSeg f.radial (KeyColumn.level.read κ₀) (E₀) i) e))
      imag (splitEndIndex t i e imag) := by
  let address := f.endpoint i e imag
  let fa := tileFaceView (f.face cols) src i
  have eq (c : KeyColumn) (m : ScalarMap P)
      (hr : scalarEqual (width := p.width) (cols address.id c) m ∈ streamRegions (cols address.id) fa f.radial e) :
      c.read (keys.dictionary address.id) = scalarAt m v := by
    have z := scalarEqual_of_mem (cols address.id c) m v
      (h _ (List.mem_append_left _ hr))
    rwa [keyRead address.id c] at z
  have kl := eq .kind (constant 4) (by simp [streamRegions])
  have rl := eq .lower (endRadius fa f.radial e) (by simp [streamRegions])
  have zl := eq .level (endHeight fa f.radial e) (by simp [streamRegions])
  rw [constant_eval] at kl
  have top : scalarAt (boxAt (f.face cols) 0) v = KeyColumn.level.read κ₀ := by
    unfold scalarAt boxAt SplitPlan.face
    rw [TensorMap.pipeMaps_eval]
    simp only [collect_cons_eval, collect_nil_eval]
    exact keyRead f.origin .level
  have coord : keys.dictionary address.id =
      .stream (streamEnds (RowEntry.tileSeg f.radial (KeyColumn.level.read κ₀) (E₀) i) e) := by
    generalize qeq : keys.dictionary address.id = q at kl rl zl ⊢
    cases q <;> norm_num [KeyColumn.read, KeyColumn.field, KeyField.read, sideField] at kl
    simp only [KeyColumn.read, KeyColumn.field, KeyField.read] at rl zl
    apply congrArg SkeletonKey.stream
    apply Prod.ext
    · rw [rl]
      cases hr : f.radial <;> fin_cases e <;>
        simp [endRadius, fa, tileFaceView_scalar, top, streamEnds, RowEntry.tileSeg, keySeg, SplitCode.decode]
    · rw [zl]
      cases hr : f.radial <;> fin_cases e <;>
        simp [endHeight, fa, tileFaceView_scalar, top, streamEnds, RowEntry.tileSeg, keySeg, SplitCode.decode]
  exact (address.partAtKey_of_mem (cols address.id) v w D same keys R₀ rfl ι₀ imag (splitEndIndex t i e imag) _
    coord (keyRead _) (fun r hr => h r (List.mem_append_right _ hr))).partBound

private theorem SplitPlan.normal_of_columns (q : SkeletonKey) (b : Bool)
    (kind : KeyColumn.kind.read q = 0) (mode : KeyColumn.mode.read q = 0)
    (rad : KeyColumn.radial.read q = if b then 1 else 0)
    (comp : KeyColumn.component.read q = if b then 0 else 2) : keyVelNormal q := by
  cases q <;> norm_num [KeyColumn.read, KeyColumn.field, KeyField.read, sideField] at kind
  simp only [KeyColumn.read, KeyColumn.field, KeyField.read, sideField] at mode rad comp
  rename_i n rb lev lo hi c a degree
  have nr : n = 0 := by exact_mod_cast mode
  have hr : rb = b := by cases b <;> cases rb <;> simp_all
  have ha : a = if b then 0 else 2 := by
    apply Fin.ext
    cases b <;> exact_mod_cast comp
  exact ⟨nr,ha.trans (by rw [hr])⟩

include keyRead keyCanonical pass in
private theorem SplitPlan.flux_of_passes (i : Fin t.tiles) (hi : (E₀).flux i = true)
    (radEq : KeyColumn.radial.read κ₀ = if f.radial then 1 else 0) :
    keyVelNormal κ₀ ∧ (E₀).evaluation.sign = 1 ∧
      (((E₀).evaluation.label = a.1.1 ∧ (E₀).evaluation.conj = false) ∨
        ((E₀).evaluation.label = -a.1.1 ∧ (E₀).evaluation.conj = true)) ∧
      (∀ e : Fin 2,
        PartBound (TreeCandidate.decode S₀ R₀) ι₀
          (.stream (streamEnds (RowEntry.tileSeg f.radial (KeyColumn.level.read κ₀) (E₀) i) e))
          false ((E₀).fre i e) ∧
        PartBound (TreeCandidate.decode S₀ R₀) ι₀
          (.stream (streamEnds (RowEntry.tileSeg f.radial (KeyColumn.level.read κ₀) (E₀) i) e))
          true ((E₀).fim i e)) ∧
      (f.radial = true → KeyColumn.level.read κ₀ ≠ 0) ∧
      (f.radial = false → (E₀).ttest i 1 0 ≠ 0 ∧
        PartBound (TreeCandidate.decode S₀ R₀) ι₀ (splitTileKey (E₀) κ₀ i 1) false ((E₀).re i 1) ∧
        PartBound (TreeCandidate.decode S₀ R₀) ι₀ (splitTileKey (E₀) κ₀ i 1) true ((E₀).im i 1)) := by
  have hf : t.flux i = true := hi
  have check (r : Region P (Tests p.width)) (hr : r ∈ f.fluxChecks cols src ι₀ i) :
      ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε) :=
    pass r (f.tile_mem cols src tree i r (by simp [hr]))
  have sh := of_decide_eq_true (guard_of_mem
    (decide (f.shape = .velocity (if f.radial then 0 else 2) ∧ reflected t.eval = false)) v
    (check _ (by simp [SplitPlan.fluxChecks,hf]) 1 zero_lt_one))
  have deg := guard_of_mem (f.radial || decide (1 < t.degree + 1)) v
    (check _ (by simp [SplitPlan.fluxChecks,hf]) 1 zero_lt_one)
  have mode := scalarEqual_of_mem (O₀ .mode) (constant 0) v
    (check _ (by simp [SplitPlan.fluxChecks,hf]))
  have kc := ((⟨f.origin, f.shape, .realLabel⟩ : PartCode p).shape_of_mem O₀ v κ₀
    (keyRead f.origin) (fun r hr => pass r (by simp [SplitPlan.regions,hr])))
  have normal : keyVelNormal κ₀ := by
    apply SplitPlan.normal_of_columns κ₀ f.radial
    · simpa only [sh.1, KeyShape.kind, Int.cast_zero] using kc.1
    · simpa only [keyRead f.origin .mode,constant_eval,Int.cast_zero] using mode
    · exact radEq
    · rw [kc.2, sh.1]
      cases f.radial <;> rfl
  have ev : (E₀).evaluation.sign = 1 ∧
      (((E₀).evaluation.label = a.1.1 ∧ (E₀).evaluation.conj = false) ∨
        ((E₀).evaluation.label = -a.1.1 ∧ (E₀).evaluation.conj = true)) := by
    have hn := sh.2
    cases ht : t.eval <;> simp [ht, reflected] at hn
    all_goals simp [SplitCode.decode, ht, EvaluationChoice.decode]
  let denominator : ScalarMap P := if f.radial then O₀ .level else f.coefficient (f.testKey i) 1 0
  have nz : scalarAt denominator v ≠ 0 := by
    have residual := check (fromKernel (ss := [[]]) (static denominator) tileSquare)
      (by simp [SplitPlan.fluxChecks,hf,denominator]) 1 zero_lt_one
    rw [kernel_mem, static_eval, scalarAt_eval] at residual
    exact TileNonzeroCheck.ne_zero (residual.1 scalarCoord)
  refine ⟨normal,ev.1,ev.2,?_,?_,?_⟩
  · intro e
    have ep (imag : Bool) :
        PartBound (TreeCandidate.decode S₀ R₀) ι₀
          (.stream (streamEnds (RowEntry.tileSeg f.radial (KeyColumn.level.read κ₀) (E₀) i) e))
          imag (splitEndIndex t i e imag) := by
      apply f.end_of_passes cols src tree v w D same keys keyRead
      intro r hr
      apply check
      simp only [SplitPlan.fluxChecks,hf,ite_true,List.mem_append]
      right
      apply List.mem_flatMap.mpr
      refine ⟨e,List.mem_finRange _,?_⟩
      cases imag
      · exact List.mem_append_left _ hr
      · exact List.mem_append_right _ hr
    have fre : (E₀).fre i e = (t.ends i e).1 := by
      change Option.map id (t.ends i e).1 = _
      cases (t.ends i e).1 <;> rfl
    have fim : (E₀).fim i e = (t.ends i e).2 := by
      change Option.map id (t.ends i e).2 = _
      cases (t.ends i e).2 <;> rfl
    rw [fre,fim]
    exact ⟨ep false,ep true⟩
  · intro hr
    simpa only [denominator,hr,ite_true,keyRead f.origin .level] using nz
  · intro hr
    have hdeg : 1 < t.degree+1 := by simpa [hr] using deg
    let d : Fin (t.degree+1) := ⟨1,hdeg⟩
    have htest : (E₀).ttest i 1 0 = scalarAt denominator v := by
      simp only [SplitCode.decode, f.testAddress i, denominator, hr,Bool.false_eq_true,ite_false]
      exact (f.dictionary_of_passes cols src tree v keys keyRead keyCanonical pass i _ 1 0
        (f.testAddress i) ((le_max_right _ _).trans f.testFits) (Nat.zero_le _)).symm
    exact ⟨htest.symm ▸ nz,
      f.checked_parts cols src tree v w D same keys keyRead keyCanonical pass i d (by simp [hf,hr,d])⟩

include keyRead keyCanonical pass in
private theorem SplitPlan.keys_of_passes (unique : Function.Injective keys.dictionary) :
    SplitKeyChecks a.1.1 κ₀ f.radial (KeyColumn.level.read κ₀) (E₀) := by
  have radEq := scalarEqual_of_mem (O₀ .radial) (constant (if f.radial then 1 else 0)) v
    (pass _ (by simp [SplitPlan.regions]))
  rw [keyRead f.origin _,constant_eval] at radEq
  have rad : KeyColumn.radial.read κ₀ = if f.radial then 1 else 0 := by cases hr : f.radial <;> simpa [hr] using radEq
  have retained := retainedAtKey_of_passes p w D same keys R₀ rfl v a.1.1 f.origin κ₀ rfl
    (fun r hr => pass r (by simp [SplitPlan.regions,hr]) 1 zero_lt_one)
  have term (i : Fin t.tiles) (d : Fin (t.degree+1)) (r : Region P (Tests p.width))
      (hr : r ∈ f.terms cols src ι₀ i d) :
      ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε) := by
    apply pass r (f.tile_mem cols src tree i r ?_)
    have hterm : r ∈ (List.finRange (t.degree+1)).flatMap (f.terms cols src ι₀ i) :=
      List.mem_flatMap.mpr ⟨d,List.mem_finRange _,hr⟩
    simp [hterm]
  have used (i : Fin t.tiles) (d : Fin (t.degree+1)) (hn : (E₀).coef i d ≠ 0) :
      f.used i d = true := by
    by_contra h
    have hu : f.used i d = false := Bool.eq_false_iff.mpr h
    have z := scalarEqual_of_mem (matrixAt src.coefficient i d) (constant 0) v
      (term i d _ (by simp [SplitPlan.terms,hu]))
    rw [matrixAt_eval,constant_eval,Int.cast_zero] at z
    change extend (fun j => read src.coefficient v (pairCoord i j)) d.val ≠ 0 at hn
    apply hn
    rw [extend_at (fun j => read src.coefficient v (pairCoord i j)) d]
    exact z
  refine ⟨(f.evaluation_of_passes cols src tree v keys keyRead pass).1,
    retained.retained unique, ?_, ?_, ?_⟩
  · intro i d hd hn
    let j : Fin (t.degree+1) := ⟨d,Finset.mem_range.mp hd⟩
    have hu := used i j hn
    have passTile (r : Region P (Tests p.width)) (hr : r ∈
        f.tileKeyChecks cols src ι₀ i j (f.retained i j) ++ retainedRegions p ι₀ (f.retained i j)) :
        ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε) :=
      term i j r (by
        unfold SplitPlan.terms
        rw [ite_eq_left hu]
        exact List.mem_append_left _ hr)
    have q := f.tileKey_of_passes cols src tree v w D same keys keyRead keyCanonical pass i j (f.retained i j)
      (fun r hr => passTile r (List.mem_append_left _ hr))
    have z := retainedAtKey_of_passes p w D same keys R₀ rfl v ι₀ (f.retained i j) _ q
      (fun r hr => passTile r (List.mem_append_right _ hr) 1 zero_lt_one)
    simpa only [keyEval_label, SplitCode.decode] using z.retained unique
  · intro i d hd hn standard
    let j : Fin (t.degree+1) := ⟨d,Finset.mem_range.mp hd⟩
    have hj := used i j hn
    have active : ((f.used i j && !(t.flux i && decide (j.val = 0))) ||
        (t.flux i && !f.radial && decide (j.val = 1))) = true := by
      simp only [hj,Bool.true_and]
      have no : (t.flux i && decide (j.val = 0)) = false :=
        Bool.eq_false_iff.mpr (fun e => standard
          ⟨(Bool.and_eq_true_iff.mp e).1, of_decide_eq_true (Bool.and_eq_true_iff.mp e).2⟩)
      simp only [no, Bool.not_false, Bool.true_or]
    have parts := f.checked_parts cols src tree v w D same keys keyRead keyCanonical pass i j active
    simpa only [SplitCode.decode, keyEval_label] using parts
  · intro i hf
    simpa only [SplitCode.decode, keyEval_label] using
      f.flux_of_passes cols src tree v w D same keys keyRead keyCanonical pass i hf rad

set_option maxHeartbeats 1300000 in
/-- Replay the split check on the row and source chosen by the installed row plan. -/
theorem SplitPlan.accounted_of_passes
    (z : Plan p) (cols : Fin p.keys → KeyColumns P)
    (cell : Values P Q) (tree : Values P p.Data) (inputs : Sources z P) (v : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh (read cell v) = D.mesh)
    (J : Fin D.mesh.count) (b : PaperVar l (read cell v) D same J) (keys : p.KeyValues)
    (f : SplitPlan p P (nativeCell l (read cell v) D same J) (datumEquiv l (read cell v) D same J b) t)
    (tag : z.reason (nativeCell l (read cell v) D same J) (datumEquiv l (read cell v) D same J b) = .split t)
    (origin : keys.dictionary f.origin = keyOf (((l.decodeWithPins (read cell v) D same).layouts J).layout b.1.1) b.2)
    (keyRead : ∀ i, (cols i).Matches v (keys.dictionary i))
    (keyCanonical : ∀ i, CanonicalKey (keys.dictionary i)) (unique : Function.Injective keys.dictionary)
    (pass : ∀ r ∈ f.regions cols (Code.splitSources (inputs _ _) tag) tree, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    (TreeRowConditions.decodeRows _ _ (z.decodePacked cell tree inputs v D same keys)).Accounted J b := by
  let w := read cell v
  let K := nativeCell l w D same J
  let a := datumEquiv l w D same J b
  let src : SplitSources P t.tiles t.testRows t.testPowers (t.degree+1) := Code.splitSources (inputs K a) tag
  have passSrc : ∀ r ∈ f.regions cols src tree, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε) := pass
  let W := TreeRowConditions.decodeRows _ _ (z.decodePacked cell tree inputs v D same keys)
  let q := keys.dictionary f.origin
  let plan := p.realize w D same keys
  let raw := TreeCandidate.Packed.tables plan (p.codes w D same keys) (read tree v)
  let tree₀ := TreeCandidate.decode plan raw
  let chosen : SplitChoice tree₀ := t.decode keys.dictionary (Equiv.refl (Fin p.slaved)) a.1.1 q src v
  let S : FaceSegment := ⟨f.radial,KeyColumn.level.read q,0,KeyColumn.lower.read q,KeyColumn.upper.read q,
    CellCalculusLayout.intervalCoef (KeyColumn.lower.read q) (KeyColumn.upper.read q)⟩
  have labelEq : a.1.1 = b.1.1 := datum_label l w D same J b
  have side := f.side_of_passes cols src tree v keys keyRead keyCanonical passSrc
  have shape := f.keys_of_passes cols src tree v w D same keys keyRead keyCanonical passSrc unique
  have basis := SplitPlan.basisSound f.basis q (cols f.origin) v (keyRead f.origin)
    (fun r hr => passSrc r (by simp [SplitPlan.regions,hr]))
  have poly : SplitPolyChecks S.radial S.level S.lo S.hi S.testCoef f.degree.val chosen :=
    splitPolynomial_of_passes (T := tree₀) t src f.coefficient v keys.dictionary (Equiv.refl _) a.1.1 q
      (fun i u d j eq hd hj => f.dictionary_of_passes cols src tree v keys keyRead keyCanonical passSrc i u d j eq
        ((Nat.lt_succ_iff.mp hd).trans ((le_max_left _ _).trans f.testFits))
        (hj.trans ((Nat.lt_succ_iff.mp hd).trans ((le_max_left _ _).trans f.testFits))))
      f.basis f.degree S rfl basis.1 basis.2
      (fun i ε hε => passSrc _ (f.tile_mem cols src tree i _ (by simp)) ε hε)
  have geom : SplitGeometryChecks S.lo S.hi chosen := by
    have h := splitGeometry_of_passes (T := tree₀) t keys.dictionary (Equiv.refl _) a.1.1 q src
      (cols f.origin .lower) (cols f.origin .upper) v
      (fun r hr => passSrc r (by simp [SplitPlan.regions,hr]))
    simpa only [S, keyRead f.origin .lower, keyRead f.origin .upper] using h
  have row : W.rowVec J b = splitTarget (Equiv.refl _) S.radial S.level chosen := by
    funext j
    have h := compareRow_at (packedRow p tree K a)
      (splitVector t src f.coefficient f.radial (cols f.origin .level) (conjugated t.eval) f.sign) v
      (passSrc _ (by simp [SplitPlan.regions, K, a, w])) j
    have eq := splitVector_at (T := tree₀) t src f.coefficient keys.dictionary (Equiv.refl (Fin p.slaved)) a.1.1 q
      f.radial (cols f.origin .level) (conjugated t.eval) f.sign v
      (keyEval_conj ..) (f.evaluation_of_passes cols src tree v keys keyRead passSrc).2
      (fun i u d j _ ht hd hj => f.dictionary_of_passes cols src tree v keys keyRead keyCanonical passSrc i u d j ht
        (hd.trans ((le_max_right _ _).trans f.testFits)) (hj.trans ((le_max_right _ _).trans f.testFits))) j
    rw [keyRead f.origin .level] at eq
    exact (packedRow_paper l w D same p tree v keys _ J b j).symm.trans (h.trans eq)
  have reason : W.reason J b = .split chosen := by
    change (z.reason K a).decode (T := tree₀) (inputs K a) v b (datumEquiv l w D same J).symm
      (relationEquiv l w D same J b) keys.dictionary (Equiv.refl _) = _
    let prove (c : Code p K a) (s : c.Sources P) (h : c = .split t) :
        c.decode (T := tree₀) s v b (datumEquiv l w D same J).symm (relationEquiv l w D same J b)
          keys.dictionary (Equiv.refl _) =
          .split (t.decode keys.dictionary (Equiv.refl _) b.1.1
            (keyOf (((l.decodeWithPins w D same).layouts J).layout b.1.1) b.2) (Code.splitSources s h) v) := by
      subst c
      rfl
    exact (prove _ _ tag).trans (by dsimp only [chosen, q, src]; rw [labelEq,origin])
  apply accounted_split_of_checks W J b chosen (Equiv.refl _) reason
    (rad := S.radial) (lev := S.level) (lo := S.lo) (hi := S.hi) (t := S.testCoef) (deg := f.degree.val)
  · exact (congrArg sideKeyGeom origin).symm.trans side
  · exact geom
  · have keyed : SplitKeyChecks b.1.1 q S.radial S.level chosen := labelEq ▸ shape
    exact origin ▸ keyed
  · exact poly
  · exact row

end
end AlpogeBuckmaster.Translation.TreeRowNative
