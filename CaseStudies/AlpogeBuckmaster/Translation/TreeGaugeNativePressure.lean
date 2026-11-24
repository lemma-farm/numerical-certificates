import Translation.TreeGaugeNativePressureData
import Translation.TreeCandidateDatumKeyCode

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode EnergyLeaf Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates (SkeletonKey keyOf)
open TreeCandidate TreeCandidate.Static TreeCandidate.Program
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeGauge (PressureFace pressureZero)
open ComplexNode.CoordinateEvaluation (sum_scalar)
open private selectedRow selectedRow_eval from Translation.CellReductionCreditNativeDatum
open private pad pad_at from Translation.TreeGaugeFaceRow
open private zeroScalar zeroVector from Translation.TreeGaugeFaceInputs
open private keyOfLayouts physicalLayout from Translation.TreeCandidateDatumKeyCode
open private scalarPositive from Translation.CellReductionCreditScalar
open private pressureCode paperCode bounds coeffAt basisArgs liftBasis strictWidth keyAt
  from Translation.TreeGaugeNativePressureData
noncomputable section

set_option maxHeartbeats 650000
set_option maxRecDepth 2400

variable {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
  (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)

set_option maxHeartbeats 1300000 in
private theorem pressureCodeDatum (K : Fin n) (a : NativeVar s K)
    (B : Breakdown.CellCert.CellAnalysis.CellBox) :
    pressureCode (KeySource.datum (P := P) K a) = paperCode (nativeDatumKey K B a) := by
  rcases a with ⟨ι,a⟩
  rcases a with a | a | a | a | a | a | a | a
  all_goals dsimp only [nativeDatumKey, keyOfLayouts, physicalLayout, CellCalculusLayout.modeLayout,
    keyOf, Sum.elim, pressureCode, paperCode, CellCalculusLayout.face]
  dsimp only [CellCalculusLayout.sideTag, Fin.cast, Fin.val]
  rfl

set_option maxHeartbeats 1300000 in
private theorem pressureCode_eq (q : KeySource P s) : pressureCode q = paperCode (q.read l w D same) := by
  cases q with
  | datum K a =>
    exact (pressureCodeDatum K a ((l.toLayout.mesh w).box K)).trans
      (congrArg paperCode (paperDatum_rowKey l w D same K a).symm)
  | velocity | gradient | pressure | corner | stream | privateKey =>
    simp only [KeySource.read, pressureCode, paperCode]

variable {l w D same}

variable {q : KeyTable P s keys} (b : BasisSources q)

abbrev BasisSources.queries (l : FiniteLayout P s k) (b : BasisSources q)
    (tree : Values P (ComplexNode.CVec total)) (a : Fin rows → Address keys) :=
  b.queriesUsing (datumKeyColumn l) tree a

abbrev BasisSources.regions {width : ℕ} (l : FiniteLayout P s k) (b : BasisSources q) :=
  b.regionsUsing (width := width) (datumKeyColumn l)

private theorem keyAt_eq (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (a : Address keys) :
    (keyAt q a).read l w D same =
      addressKey (fun i => (q.dictionary i).read l w D same) a := by
  rcases a with ⟨label, none | i⟩ <;> rfl

private theorem columns_at (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (q : KeySource P s) (c : KeyColumn) :
    CellReductionCredit.scalarAt (q.columnMap (datumKeyColumn l) c) w = c.read (q.read l w D same) :=
  q.columnMap_eval l w D same (datumKeyColumn l)
    (fun K a c => datumKeyColumn_at l w D same K a c _) c

private theorem bound_at (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (a : Address keys) :
    let f := PressureFace.ofKey ((keyAt q a).read l w D same)
    CellReductionCredit.scalarAt (bounds (datumKeyColumn l) q a .lower) w = f.low ∧
      CellReductionCredit.scalarAt (bounds (datumKeyColumn l) q a .upper) w = f.high := by
  unfold bounds
  rw [pressureCode_eq l w D same]
  have lower := columns_at l w D same (keyAt q a) .lower
  have upper := columns_at l w D same (keyAt q a) .upper
  generalize (keyAt q a).read l w D same = key at lower upper ⊢
  cases key <;>
    simp only [paperCode, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_false, ite_true,
      PressureFace.ofKey] <;>
    first | exact ⟨lower, upper⟩ | exact ⟨rfl, rfl⟩

private theorem basis_checked (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (pass : ∀ r ∈ b.regions (width := width) l, ∀ ε > 0, r.Mem w (tests (fun _ => 0) ε))
    (i : Fin keys) (present : (pressureCode (q.dictionary i)).isSome = true) :
    let f := PressureFace.ofKey ((q.dictionary i).read l w D same)
    CellBasis.Checked (Program.read (b.coefficients i) w) 0 f.low f.high := by
  intro f
  constructor
  intro r hr ε positive
  have included : liftBasis (width := width) (datumKeyColumn l) b i r ∈ b.regions l := by
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange i,?_⟩
    simp only [present, ite_true]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have check := pass _ included ε positive
  have readBounds := bound_at (q := q) l w D same (0,some i)
  have args : (basisArgs (width := width) (datumKeyColumn l) b i).eval (.cons w (tests (fun _ => 0) ε)) =
      .cons (Program.read (b.coefficients i) w) (CellBasis.samples f.low f.high ε) := by
    simp only [basisArgs, TensorMap.pairMaps_eval, static_eval, collect_cons_eval, collect_nil_eval, slack_eval]
    rw [show Program.read (bounds (datumKeyColumn l) q (0,some i) .lower) w = fun _ => f.low from
      funext fun o => (congrArg _ (show o = CellReductionCredit.scalarCoord from
        funext fun j => j.elim0)).trans readBounds.1]
    rw [show Program.read (bounds (datumKeyColumn l) q (0,some i) .upper) w = fun _ => f.high from
      funext fun o => (congrArg _ (show o = CellReductionCredit.scalarCoord from
        funext fun j => j.elim0)).trans readBounds.2]
    rfl
  unfold liftBasis Region.Mem at check
  rw [TensorMap.pipeMaps_eval, args] at check
  exact check

private theorem width_positive (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (pass : ∀ r ∈ b.regions (width := width) l, ∀ ε > 0, r.Mem w (tests (fun _ => 0) ε))
    (i : Fin keys) (present : (pressureCode (q.dictionary i)).isSome = true) :
    let f := PressureFace.ofKey ((q.dictionary i).read l w D same)
    f.low < f.high := by
  intro f
  have included : strictWidth (q := q) (width := width) (datumKeyColumn l) i ∈ b.regions l := by
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange i,?_⟩
    simp only [present, ite_true, List.mem_cons, true_or]
  have check := pass _ included 1 zero_lt_one
  have readBounds := bound_at (q := q) l w D same (0,some i)
  change allPositive [[]] ((static _).eval (.cons w (tests (fun _ : Fin width => 0) 1))) at check
  rw [static_eval] at check
  have h := scalarPositive _ check
  change (0 : ℝ) < Program.read (((bounds (datumKeyColumn l) q (0,some i) .lower).pairMaps
    (bounds (datumKeyColumn l) q (0,some i) .upper)).pipeMaps (_ : TensorMap [R0,R0] [R0]))
      w CellReductionCredit.scalarCoord at h
  rw [read_pairKernel] at h
  change 0 < (∑ lo : Coord [], ∑ hi : Coord [],
    (Program.read (bounds (datumKeyColumn l) q (0,some i) .upper) w hi -
      Program.read (bounds (datumKeyColumn l) q (0,some i) .lower) w lo)) at h
  have lo (o : Coord []) : Program.read (bounds (datumKeyColumn l) q (0,some i) .lower) w o = f.low :=
    (congrArg _ (show o = CellReductionCredit.scalarCoord from funext fun j => j.elim0)).trans readBounds.1
  have hi (o : Coord []) : Program.read (bounds (datumKeyColumn l) q (0,some i) .upper) w o = f.high :=
    (congrArg _ (show o = CellReductionCredit.scalarCoord from funext fun j => j.elim0)).trans readBounds.2
  apply sub_pos.mp
  simpa only [lo,hi,sum_scalar] using h

private theorem flags_eq (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (a : Address keys) :
    let key := addressKey (fun i => (q.dictionary i).read l w D same) a
    active q a = pressureZero key ∧ radial q a = (PressureFace.ofKey key).radial := by
  rcases a with ⟨label,none | i⟩
  · exact ⟨rfl,rfl⟩
  change ((pressureCode (q.dictionary i)).map fun p => decide (p.1 = 0)).getD false =
      pressureZero ((q.dictionary i).read l w D same) ∧
    ((pressureCode (q.dictionary i)).map fun p => p.2.1).getD false =
      (PressureFace.ofKey ((q.dictionary i).read l w D same)).radial
  rw [pressureCode_eq l w D same]
  cases (q.dictionary i).read l w D same <;> exact ⟨rfl,rfl⟩

private theorem pressureFace_of_code (key : SkeletonKey) (canonical : CanonicalKey key)
    (p : ℤ × Bool × ℕ) (eq : paperCode key = some p) :
    let f := PressureFace.ofKey key
    f.degree = p.2.2 ∧ f.testCoef = CellCalculusLayout.intervalCoef f.low f.high := by
  cases key <;> simp_all [paperCode, PressureFace.ofKey, CanonicalKey]
  exact congrArg (fun p : ℤ × Bool × ℕ => p.2.2) eq

private theorem pressureFace_of_no_code (key : SkeletonKey) (eq : paperCode key = Option.none) :
    PressureFace.ofKey key = PressureFace.ofKey .private_ := by
  cases key <;> simp_all [paperCode, PressureFace.ofKey]

set_option maxHeartbeats 1700000 in
private theorem coefficient_at (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (pass : ∀ r ∈ b.regions (width := width) l, ∀ ε > 0, r.Mem w (tests (fun _ => 0) ε))
    (a : Address keys) (j : Fin (b.degree+1)) :
    let f := PressureFace.ofKey (addressKey (fun i => (q.dictionary i).read l w D same) a)
    Program.read (coeffAt b a) w (vecCoord j) =
      if j.val < f.degree+1 then f.testCoef f.degree j.val else 0 := by
  rcases a with ⟨label,none | i⟩
  · change (0 : ℝ) = if j.val < 1 then 0 else 0
    simp
  intro f
  let key := (q.dictionary i).read l w D same
  have code := pressureCode_eq l w D same (q.dictionary i)
  have canonical : CanonicalKey key :=
    (q.dictionary i).canonical l w D same (fun K a => datumKey_canonical l w D same K a)
  by_cases present : (pressureCode (q.dictionary i)).isSome = true
  · have existsCode : ∃ p, pressureCode (q.dictionary i) = some p := by
      cases hp : pressureCode (q.dictionary i) with
      | none => simp [hp] at present
      | some p => exact ⟨p,rfl⟩
    obtain ⟨p,hp⟩ := existsCode
    have data : f.degree = p.2.2 ∧ f.testCoef = CellCalculusLayout.intervalCoef f.low f.high :=
      pressureFace_of_code key canonical p (code.symm.trans hp)
    let d : Fin (b.degree+1) := ⟨((pressureCode (q.dictionary i)).map fun p => p.2.2).getD 0,
      Nat.lt_succ_of_le (b.fits i)⟩
    have degree : d.val = f.degree := by simp [d, hp, data.1]
    change Program.read (coeffAt b (label,some i)) w (vecCoord j) = _
    simp only [coeffAt, present, ite_true, read_pipeMaps]
    change Program.read (pad (d.val+1) (b.degree+1))
      (Program.read (selectedRow d) (Program.read (b.coefficients i) w)) (vecCoord j) = _
    rw [pad_at]
    by_cases hj : j.val < d.val+1
    · rw [dite_eq_left hj]
      let j' : Fin (d.val+1) := ⟨j.val,hj⟩
      have selected : Program.read (selectedRow d) (Program.read (b.coefficients i) w) (vecCoord j') =
          Program.read (b.coefficients i) w (pairCoord d (j'.castLE d.isLt)) :=
        selectedRow_eval d _ j'
      rw [selected]
      have poly := CellBasis.rowPoly_canonical (width_positive b l w D same pass i present)
        (fun x _ => by simp) (basis_checked b l w D same pass i present) d
      rw [show (fun x : ℝ => x^(0 : ℕ)) = fun _ => 1 from funext fun x => pow_zero x] at poly
      have coeff := congrArg (fun p : Polynomial ℝ => p.coeff j.val) poly
      simp only [CellBasis.rowPoly_coeff, dite_eq_left j.isLt] at coeff
      rw [← degree, ite_eq_left hj, data.2]
      exact coeff
    · rw [dite_eq_right hj, ← degree, ite_eq_right hj]
  · have noCode : pressureCode (q.dictionary i) = none := Option.isNone_iff_eq_none.mp (by
      cases h : pressureCode (q.dictionary i) <;> simp_all)
    have noFace : f = PressureFace.ofKey .private_ :=
      pressureFace_of_no_code key (code.symm.trans noCode)
    rw [noFace]
    change Program.read (coeffAt b (label,some i)) w (vecCoord j) = _
    simp only [coeffAt, noCode, Option.isSome_none, Bool.false_eq_true, ite_false, PressureFace.ofKey]
    change (0 : ℝ) = if j.val < 1 then 0 else 0
    simp

set_option maxHeartbeats 1800000 in
/-- The same finite coefficient tests drive incidence, kernel, transport and
unit cover on every query of the decoded dictionary. -/
theorem BasisSources.queries_match (l : FiniteLayout P s k) (b : BasisSources q)
    (tree : Values P (ComplexNode.CVec total)) (a : Fin rows → Address keys)
    (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (pass : ∀ r ∈ b.regions (width := width) l, ∀ ε > 0, r.Mem w (tests (fun _ => 0) ε)) :
    (b.queries l tree a).Matches w (fun i => (q.dictionary i).read l w D same) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,fun r => (flags_eq l w D same (a r)).1,
    fun r => (flags_eq l w D same (a r)).2⟩
  · intro r
    change (PressureFace.ofKey (addressKey (fun i => (q.dictionary i).read l w D same) (a r))).degree + 1 ≤ _
    rcases eq : (a r).2 with _ | i
    · simp [addressKey, eq, PressureFace.ofKey]
    · have bound := b.fits i
      rw [pressureCode_eq l w D same] at bound
      simp only [addressKey, eq, Option.map_some, Option.getD_some]
      generalize (q.dictionary i).read l w D same = key at bound ⊢
      cases key <;> simp_all [paperCode, PressureFace.ofKey]
  · intro r j
    change Program.read (stackRows (coeffAt b ∘ a)) w (pairCoord r j) = _
    rw [stackRows_read]
    exact coefficient_at b l w D same pass (a r) j
  · intro r
    change Program.read (stackScalars (fun i => bounds (datumKeyColumn l) q (a i) .lower)) w (vecCoord r) =
      (PressureFace.ofKey (addressKey (fun i => (q.dictionary i).read l w D same) (a r))).low
    rw [stackScalars_read, ← keyAt_eq l w D same (a r)]
    exact (bound_at l w D same (a r)).1
  · intro r
    change Program.read (stackScalars (fun i => bounds (datumKeyColumn l) q (a i) .upper)) w (vecCoord r) =
      (PressureFace.ofKey (addressKey (fun i => (q.dictionary i).read l w D same) (a r))).high
    rw [stackScalars_read, ← keyAt_eq l w D same (a r)]
    exact (bound_at l w D same (a r)).2
  · intro r
    change Program.read (tree.pipeMaps (Packed.intVector (fun i => if radial q (a i) then 1 else 0))) w (vecCoord r) = _
    rw [read_pipeMaps]
    have flag := congrFun (Packed.intVector_read
      (fun i : Fin rows => if radial q (a i) then 1 else 0) (Program.read tree w)) (vecCoord r)
    change Program.read (Packed.intVector (fun i : Fin rows => if radial q (a i) then 1 else 0))
      (Program.read tree w) (vecCoord r) = (if radial q (a r) then 1 else 0 : ℤ) at flag
    exact flag.trans (congrArg (fun f : Bool => if f then (1 : ℤ) else 0) (flags_eq l w D same (a r)).2)

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
