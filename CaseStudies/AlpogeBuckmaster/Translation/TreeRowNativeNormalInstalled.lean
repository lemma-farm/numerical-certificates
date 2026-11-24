import Translation.TreeRowNativeNormalProgram
import Translation.TreeRowReasonNormal
import Translation.TreeRowNativeRead
import Translation.TreeRowNativeFluxTransport

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode ComplexNode EnergyLeaf
open Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellFormula Breakdown.CellCert.CellAnalysis
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidate.Program TreeRowReason CellReductionCredit
open private NormalPlan.testDegree NormalPlan.momentDegree NormalPlan.sources from Translation.TreeRowNativeNormalProgram
open private vec_eta pair_eta from Translation.TreeCandidate
open private layout_eq datumType_eq from Translation.TreeRowNative
open private datum_eq from Translation.CellCalculusRecordCore
open private layoutIndex_eq layoutSides from Translation.TreeRowNativeFluxAddress
open private layoutDimensions FluxAddress.velocity_transport resolved_transport resolved_native castSet_val
  from Translation.TreeRowNativeFluxTransport
open private nativeLayout from Translation.TreeRowNativeNormalAddress
noncomputable section
set_option hygiene false
set_option maxRecDepth 2000

attribute [local irreducible] NormalPolyChecks NormalResidualChecks

variable {shift : RowShift.Layout n} {K : Fin n} {a : NativeVar shift K}
variable {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

variable (f : NormalPlan P shift K a degree)

private abbrev NormalPlan.face (cell : Values P Q) (v : Tensor P) (l : FiniteLayout Q shift k) :=
  readFace (l := l) cell v K f.address.tag

/-- Decode the numerical residuals before transporting to the dependent paper mesh. -/
private structure NormalPlan.Passed (z : Plan p) (cell : Values P Q) (tree : Values P p.Data)
    (coef : Values P (Vec (degree + 1))) (v : Tensor P) : Prop where
  order : (f.face cell v l).lo < (f.face cell v l).hi
  basis : CellBasis.Checked (read f.basis v) 0 (f.face cell v l).lo (f.face cell v l).hi
  poly : NormalPolyChecks (f.face cell v l) f.address.degree degree
    (extend (fun i => read coef v (vecCoord i))) f.address.radial
  row : NormalResidualChecks f.address.radial ((NormalPlan.sources f cell tree coef).decode v)
  degreeRank : ∀ c, z.nativeAvailable a (f.address.velocity f.address.degree.castSucc c)
  momentRank : ∀ (i : Fin (degree + 1)) c, z.nativeAvailable a (f.address.velocity (i.castLE f.bound) c)
  cornerRank : ∀ (e : Fin 2) c b, f.address.corner e c = some b → z.nativeAvailable a b

section FinitePlayback

variable (z : Plan p) (cell : Values P Q) (tree : Values P p.Data)
    (coef : Values P (Vec (degree + 1))) (v : Tensor P)

local notation "face₀" => f.face cell v l
local notation "faceView" => faceOn (l := l) cell K f.address.tag
local notation "src₀" => NormalPlan.sources f cell tree coef
local notation "PassedTests" =>
  ∀ r ∈ f.regions z cell tree coef, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)

private theorem normalFaceOrder (mesh : IsCellMesh (l.toLayout.mesh (read cell v))) :
    (face₀).lo < (face₀).hi := by
  have box := mesh.box_valid K
  unfold NormalPlan.face readFace CellCalculusLayout.face
  by_cases h : f.address.tag.val < 2
  · simpa [h] using box.z_order.2
  · simpa [h] using box.r_order.2

set_option maxHeartbeats 450000 in
private theorem normalBasisChecked (pass : PassedTests) :
    CellBasis.Checked (read f.basis v) 0 (face₀).lo (face₀).hi := by
  have h := faceBasis_of_passes (width := p.width) faceView f.basis v
    (fun r hr => pass r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))))
  rwa [faceOn_scalar cell v K f.address.tag 2, faceOn_scalar cell v K f.address.tag 3] at h

set_option maxHeartbeats 450000 in
private theorem normalPolyChecked (order : (face₀).lo < (face₀).hi)
    (basis : CellBasis.Checked (read f.basis v) 0 (face₀).lo (face₀).hi) (pass : PassedTests) :
    NormalPolyChecks face₀ f.address.degree degree (extend (fun i => read coef v (vecCoord i)))
      f.address.radial :=
  normalPolynomial_of_passes f.basis (NormalPlan.testDegree f) (NormalPlan.momentDegree f) coef f.address.radial
    v face₀ rfl order basis (pass _ List.mem_cons_self)

set_option maxHeartbeats 450000 in
private theorem normalRecurrenceChecked (pass : PassedTests) :
    NormalResidualChecks f.address.radial ((src₀).decode v) :=
  (src₀).passes (width := p.width) f.address.radial v (fun ε hε =>
    pass ((src₀).region f.address.radial)
      (by simp only [NormalPlan.regions, List.mem_cons, true_or, or_true]) ε hε)

set_option maxHeartbeats 450000 in
private theorem normalPassed (mesh : IsCellMesh (l.toLayout.mesh (read cell v)))
    (pass : PassedTests) : f.Passed z cell tree coef v := by
  have order := normalFaceOrder (l := l) f cell v mesh
  have basis := normalBasisChecked f z cell tree coef v pass
  obtain ⟨deg, moments, corners⟩ := f.address.ranks_of_passes f.bound z tree v
    (fun r hr => pass r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
      1 zero_lt_one)
  exact ⟨order, basis, normalPolyChecked f z cell tree coef v order basis pass,
    normalRecurrenceChecked f z cell tree coef v pass, deg, moments, corners⟩

end FinitePlayback

private theorem Code.normal_of_tag {c : Code p K a} (m : c.Sources P) (v : Tensor P)
    {D : CellLayerData k C e mE} {R : CellCalculusEntry D} {T : TreeEntry D R}
    {J : Fin D.mesh.count} (b : CellVar D.mesh J (R.layouts J))
    (datum : NativeVar shift K ≃ CellVar D.mesh J (R.layouts J))
    (rel : NativeRel shift K a ≃ ((R.layouts J).layout b.1.1).RelIndex)
    (dictionary : Fin p.keys → Breakdown.CellCert.CellCoordinates.SkeletonKey)
    (part : Fin p.slaved ≃ T.Slaved) (tag : c = .normal degree) :
    c.decode m v b datum rel dictionary part =
      .normal (extend (fun j => read (Code.normalCoefficients m tag) v (vecCoord j))) degree := by
  subst c
  rfl

variable (z : Plan p) (cell : Values P Q) (tree : Values P p.Data) (m : Sources z P)
    (v : Tensor P) (D : CellLayerData k C e mE) (same : l.toLayout.mesh (read cell v) = D.mesh)
    (keys : p.KeyValues) (J : Fin D.mesh.count) (b : PaperVar l (read cell v) D same J)

local notation "u" => read cell v
local notation "R₀" => l.decodeWithPins u D same
local notation "D₀" => l.withCharges u D same
local notation "idx" => nativeCell l u D same J
local notation "atDatum" => datumEquiv l u D same J
local notation "s₀" => p.realize u D same keys
local notation "raw" => TreeCandidate.Packed.tables s₀ (p.codes u D same keys) (read tree v)
local notation "rows" => z.decodePacked cell tree m v D same keys
local notation "W" => TreeRowConditions.decodeRows s₀ raw rows

attribute [local ext] NormalResidualTables

/-- The constructor axes and the face data survive the native-to-paper transport. -/
private structure NormalLinks (f : NormalPlan P shift idx (atDatum b) degree)
    (choice : NormalChoice (D := D₀) (R := R₀) (K := J) b) : Prop where
  face : choice.segment = f.face cell v l
  radial : choice.segment.radial = f.address.radial
  degree_eq : choice.degree.val = f.address.degree.val
  azimuth_eq : azimuth (normalLayout R₀ J b).order choice.mode =
    azimuth shift.rows.azimuthOrder f.address.mode
  shape : b.2 = CellDatum.sideGradient choice.mode choice.side choice.gradientComponent choice.degree
  bound : degree + 1 ≤ (normalLayout R₀ J b).degSide + 2
  velocity : ∀ c, atDatum (choice.degreeSource c) = f.address.velocity f.address.degree.castSucc c
  moment : ∀ i c, atDatum (choice.momentSource bound i c) = f.address.velocity (i.castLE f.bound) c
  corner : ∀ e c, f.address.corner e c =
    ((normalLayout R₀ J b).segEnd choice.side e).map (fun a => atDatum (choice.cornerSource a c))

section Normalize

variable (f : NormalPlan P shift idx (atDatum b) degree)

private def faceAddress : FluxAddress shift idx (atDatum b) :=
  ⟨f.address.mode, f.address.side⟩

private theorem normalLayout_at :
    normalLayout R₀ J b = CellCalculusLayout.layout shift (l.toLayout.rowData u) idx (atDatum b).1.val :=
  (layout_eq l u D same J b.1.val).trans
    (congrArg (CellCalculusLayout.layout shift (l.toLayout.rowData u) idx) (datum_label l u D same J b).symm)

private theorem normalSideDegree :
    (normalLayout R₀ J b).degSide = (nativeLayout shift idx (atDatum b)).degSide :=
  (congrArg CellLayout.degSide (normalLayout_at cell v D same J b)).trans
    (layoutDimensions (shift := shift) (l.toLayout.rowData u) (fun _ => 0) idx (atDatum b).1.val).2.1

private def normalChoice : NormalChoice (D := D₀) (R := R₀) (K := J) b :=
  let a := faceAddress cell v D same J b f
  ⟨a.paperMode u D same J b, a.paperSide u D same J b,
    f.address.degree.cast (congrArg (· + 1) (normalSideDegree cell v D same J b).symm)⟩

local notation "q₀" => normalChoice cell v D same J b f

set_option maxHeartbeats 240000 in
private theorem normalChoiceFace :
    (q₀).segment = f.face cell v l ∧ (q₀).segment.radial = f.address.radial ∧
      (q₀).degree.val = f.address.degree.val ∧
      azimuth (normalLayout R₀ J b).order (q₀).mode = azimuth shift.rows.azimuthOrder f.address.mode := by
  let a := faceAddress cell v D same J b f
  refine ⟨a.paperFace u D same J b, a.radial_eq u D same J b, rfl, ?_⟩
  have order : (normalLayout R₀ J b).order = shift.rows.azimuthOrder :=
    (congrArg CellLayout.order (normalLayout_at cell v D same J b)).trans rfl
  change azimuth (normalLayout R₀ J b).order (a.paperMode u D same J b) = _
  rw [order, a.paperMode_val u D same J b]
  rfl

private theorem normalDatumType :
    (normalLayout R₀ J b).Datum = (nativeLayout shift idx (atDatum b)).Datum :=
  (congrArg CellLayout.Datum (normalLayout_at cell v D same J b)).trans
    (datum_eq shift (l.toLayout.rowData u) (fun _ => 0) idx (atDatum b).1.val)

set_option maxHeartbeats 450000 in
private theorem normalDatumCast (x : (normalLayout R₀ J b).Datum) :
    atDatum ⟨b.1, x⟩ = ⟨(atDatum b).1, cast (normalDatumType cell v D same J b) x⟩ := by
  let M := (shift.mesh.cells idx).resolved
  let resolved : D.mesh.resolved J = M :=
    (resolved_transport D same J).trans (resolved_native (l := l) u idx)
  let label := congrArg (fun s : Finset (ℤ × ℤ) => (↥s : Type)) resolved
  let F (i : D.mesh.resolved J) := ((R₀).layouts J |>.layout i.val).Datum
  let G (i : M) := (CellCalculusLayout.layout shift (fun _ => 0) idx i.val).Datum
  have family (i : D.mesh.resolved J) : F i = G (cast label i) :=
    (congrArg CellLayout.Datum (layout_eq l u D same J i.val)).trans
      ((datum_eq shift (l.toLayout.rowData u) (fun _ => 0) idx i.val).trans (congrArg
        (fun j : ℤ × ℤ => (CellCalculusLayout.layout shift (fun _ => 0) idx j).Datum)
        (castSet_val resolved i).symm))
  exact castSigma_replace label family (datumType_eq l u D same J) b
    (normalDatumType cell v D same J b) x

private theorem castNormalConstructors
    {M N : Finset ℤ} {a a' d d' s s' p p' c c' : ℕ}
    (hm : M = N) (ha : a = a') (hd : d = d') (hs : s = s') (hp : p = p') (hc : c = c')
    (eq : CellDatum M a d s p c = CellDatum N a' d' s' p' c') (mode : N) (side : Fin s') :
    (∀ (j : Fin 3) (i : Fin (d'+1)),
      cast eq (CellDatum.sideGradient (cast (congrArg (fun t : Finset ℤ => (↥t : Type)) hm.symm) mode)
        (side.cast hs.symm) j (i.cast (congrArg (· + 1) hd.symm))) = CellDatum.sideGradient mode side j i) ∧
    (∀ (j : Fin 3) (i : Fin c),
      cast eq (CellDatum.cornerVelocity (cast (congrArg (fun t : Finset ℤ => (↥t : Type)) hm.symm) mode)
        i j) = CellDatum.cornerVelocity mode (i.cast hc) j) := by
  subst N a' d' s' p' c'
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem normalCornerCount :
    (normalLayout R₀ J b).cornerCount = (nativeLayout shift idx (atDatum b)).cornerCount :=
  (congrArg CellLayout.cornerCount (normalLayout_at cell v D same J b)).trans
    (layoutDimensions (shift := shift) (l.toLayout.rowData u) (fun _ => 0) idx (atDatum b).1.val).2.2.2

set_option maxHeartbeats 450000 in
private theorem normalChoiceConstructors :
    (∀ (c : Fin 3),
      atDatum ⟨b.1, CellDatum.sideGradient (q₀).mode (q₀).side c (q₀).degree⟩ =
        ⟨(atDatum b).1, CellDatum.sideGradient f.address.mode f.address.side c f.address.degree⟩) ∧
    (∀ (c : Fin 3) (i : Fin (normalLayout R₀ J b).cornerCount),
      atDatum ((q₀).cornerSource i c) =
        ⟨(atDatum b).1, CellDatum.cornerVelocity f.address.mode (i.cast (normalCornerCount cell v D same J b)) c⟩) := by
  let H := normalLayout_at cell v D same J b
  let dims := layoutDimensions (shift := shift) (l.toLayout.rowData u) (fun _ => 0) idx (atDatum b).1.val
  let axes := layoutIndex_eq u D same J b
  have h := castNormalConstructors axes.1 ((congrArg CellLayout.degCoef H).trans dims.1)
    (normalSideDegree cell v D same J b) axes.2 ((congrArg CellLayout.presCount H).trans dims.2.2.1)
    (normalCornerCount cell v D same J b) (normalDatumType cell v D same J b) f.address.mode f.address.side
  refine ⟨?_, ?_⟩
  · intro c
    exact (normalDatumCast cell v D same J b _).trans
      (congrArg (Sigma.mk (atDatum b).1) (h.1 c f.address.degree))
  · intro c i
    exact (normalDatumCast cell v D same J b _).trans
      (congrArg (Sigma.mk (atDatum b).1) (h.2 c i))

set_option maxHeartbeats 300000 in
private theorem normalChoiceDatum :
    b.2 = CellDatum.sideGradient (q₀).mode (q₀).side (q₀).gradientComponent (q₀).degree := by
  have component : (q₀).gradientComponent = if f.address.radial then 0 else 2 := by
    change (if (q₀).segment.radial then 0 else 2) = _
    rw [(normalChoiceFace cell v D same J b f).2.1]
  have eq : b = ⟨b.1, CellDatum.sideGradient (q₀).mode (q₀).side (q₀).gradientComponent (q₀).degree⟩ := by
    apply (atDatum).injective
    rw [(normalChoiceConstructors cell v D same J b f).1, component]
    exact congrArg (Sigma.mk (atDatum b).1) f.shape
  exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2

private theorem castSegmentCorners {A B : CellLayout} {count : ℕ} (eq : A = B)
    (paper : A.cornerCount = count) (native : B.cornerCount = count)
    (side : Fin B.segCount) (i : Fin 2) :
    (A.segEnd (side.cast (congrArg CellLayout.segCount eq).symm) i).map (Fin.cast paper) =
      (B.segEnd side i).map (Fin.cast native) := by
  subst B
  rfl

section CornerAxes

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusLayout.layout CellCalculusLayout.modeLayout

private theorem nativeSegmentCorners (x y : Tensor (RowShift.Data shift)) (I : Fin n)
    (ι : ℤ × ℤ) (side : ℕ) (e : Fin 2)
    (hx : side < (CellCalculusLayout.layout shift x I ι).segCount)
    (hy : side < (CellCalculusLayout.layout shift y I ι).segCount)
    (corners : (CellCalculusLayout.layout shift y I ι).cornerCount =
      (CellCalculusLayout.layout shift x I ι).cornerCount) :
    ((CellCalculusLayout.layout shift y I ι).segEnd ⟨side,hy⟩ e).map (Fin.cast corners) =
      (CellCalculusLayout.layout shift x I ι).segEnd ⟨side,hx⟩ e := by
  change (CellCalculusLayout.cornerAt (shift.mesh.cells I).axis
    (CellCalculusLayout.endPair (CellCalculusLayout.sideTag (shift.mesh.cells I).axis ⟨side,hy⟩) e)).map id = _
  simp

end CornerAxes

set_option maxHeartbeats 285000 in
private theorem normalCornerEndpoint (e : Fin 2) :
    ((normalLayout R₀ J b).segEnd (q₀).side e).map (Fin.cast (normalCornerCount cell v D same J b)) =
      (nativeLayout shift idx (atDatum b)).segEnd f.address.side e := by
  let A := normalLayout R₀ J b
  let B := CellCalculusLayout.layout shift (l.toLayout.rowData u) idx (atDatum b).1.val
  have H : A = B := normalLayout_at cell v D same J b
  let count := (layoutSides (shift := shift) (fun _ => 0) idx (atDatum b).1.val).trans
    (layoutSides (shift := shift) (l.toLayout.rowData u) idx (atDatum b).1.val).symm
  have bound : f.address.side.val < B.segCount :=
    Nat.lt_of_lt_of_le f.address.side.isLt (Nat.le_of_eq count)
  let i : Fin B.segCount := ⟨f.address.side.val, bound⟩
  have side : (q₀).side = i.cast (congrArg CellLayout.segCount H).symm := by
    apply Fin.ext
    calc
      (q₀).side.val = f.address.side.val :=
        Fin.val_cast (layoutIndex_eq u D same J b).2.symm f.address.side
      _ = (i.cast (congrArg CellLayout.segCount H).symm).val := (Fin.val_cast _ i).symm
  let corners := (layoutDimensions (shift := shift) (l.toLayout.rowData u) (fun _ => 0)
    idx (atDatum b).1.val).2.2.2
  have atSide := congrArg (fun j : Fin A.segCount =>
    (A.segEnd j e).map (Fin.cast (normalCornerCount cell v D same J b))) side
  have matched := castSegmentCorners H (normalCornerCount cell v D same J b) corners i e
  have endpoint := nativeSegmentCorners (shift := shift) (fun _ => 0) (l.toLayout.rowData u) idx
    (atDatum b).1.val f.address.side.val e f.address.side.isLt
    bound corners
  exact atSide.trans (matched.trans endpoint)

set_option maxHeartbeats 250000 in
private theorem normalChoiceCorners :
    ∀ e c, f.address.corner e c =
      ((normalLayout R₀ J b).segEnd (q₀).side e).map (fun a => atDatum ((q₀).cornerSource a c)) := by
  intro e c
  let nativeCorner (i : Fin (nativeLayout shift idx (atDatum b)).cornerCount) : NativeVar shift idx :=
    ⟨(atDatum b).1, CellDatum.cornerVelocity f.address.mode i c⟩
  let paperEnds := (normalLayout R₀ J b).segEnd (q₀).side e
  let toNative := Fin.cast (normalCornerCount cell v D same J b)
  have corners : (nativeCorner ∘ toNative) = fun i => atDatum ((q₀).cornerSource i c) :=
    funext fun i => ((normalChoiceConstructors cell v D same J b f).2 c i).symm
  calc
    f.address.corner e c = (paperEnds.map toNative).map nativeCorner :=
      congrArg (Option.map nativeCorner) (normalCornerEndpoint cell v D same J b f e).symm
    _ = paperEnds.map (fun i => atDatum ((q₀).cornerSource i c)) := by
      rw [Option.map_map, corners]

private theorem normalLinks :
    ∃ q : NormalChoice (D := D₀) (R := R₀) (K := J) b, NormalLinks cell v D same J b f q := by
  obtain ⟨face, radial, deg, mode⟩ := normalChoiceFace cell v D same J b f
  let a := faceAddress cell v D same J b f
  have bound : degree + 1 ≤ (normalLayout R₀ J b).degSide + 2 := by
    rw [normalSideDegree cell v D same J b]
    exact f.bound
  refine ⟨q₀, ⟨face, radial, deg, mode, normalChoiceDatum cell v D same J b f, bound, ?_, ?_,
    normalChoiceCorners cell v D same J b f⟩⟩
  · intro c
    exact FluxAddress.velocity_transport u D same J b a c f.address.degree
      (q₀).degree.castSucc.isLt f.address.degree.castSucc.isLt
  · intro i c
    exact FluxAddress.velocity_transport u D same J b a c i
      (i.castLE bound).isLt (i.castLE f.bound).isLt

end Normalize

variable (f : NormalPlan P shift idx (atDatum b) degree) (tag : z.reason idx (atDatum b) = .normal degree)
local notation "coef₀" => Code.normalCoefficients (m idx (atDatum b)) tag
local notation "pcoef₀" => extend (fun i => read coef₀ v (vecCoord i))

set_option maxHeartbeats 600000 in
private theorem normalIndices (q : NormalChoice (D := D₀) (R := R₀) (K := J) b)
    (g : NormalLinks cell v D same J b f q)
    (facts : f.Passed z cell tree coef₀ v) : NormalIndexChecks W q degree := by
  refine ⟨g.shape, g.bound, ?_, ?_, ?_⟩
  · intro e a he c
    have corner : f.address.corner e c = some (atDatum (q.cornerSource a c)) := by
      rw [g.corner, he, Option.map_some]
    obtain ⟨rank,active⟩ := facts.cornerRank e c _ corner
    exact z.availableBefore u v m D same keys raw J b _ rank active
  · intro c
    obtain ⟨rank,active⟩ := facts.degreeRank c
    apply z.availableBefore u v m D same keys raw J b (q.degreeSource c)
    · rwa [g.velocity]
    · rwa [g.velocity]
  · intro i c
    obtain ⟨rank,active⟩ := facts.momentRank i c
    apply z.availableBefore u v m D same keys raw J b (q.momentSource g.bound i c)
    · rwa [g.moment]
    · rwa [g.moment]

set_option maxHeartbeats 850000 in
private theorem normalTables_link (q : NormalChoice (D := D₀) (R := R₀) (K := J) b)
    (g : NormalLinks cell v D same J b f q) (facts : f.Passed z cell tree coef₀ v) :
    (NormalPlan.sources f cell tree coef₀).decode v =
      normalTables W q (Equiv.refl (Fin p.slaved)) pcoef₀ degree := by
  have component : q.velocityComponent = if f.address.radial then 2 else 0 := by
    change (if q.segment.radial then 2 else 0) = _
    rw [g.radial]
  have scalars := NormalSources.ofFace_scalars p cell tree v (f.address.rows f.bound) coef₀
    f.address.tag f.address.mode f.basis (NormalPlan.testDegree f) facts.order facts.basis
  have testDegreeVal : (NormalPlan.testDegree f).val = f.address.degree.val := rfl
  have packed (x : PaperVar l u D same J) (j : Fin p.slaved) :
      read (packedVector p tree idx (atDatum x)) v (vecCoord j) = (W).rowVec J x j := by
    rw [packedVector_at]
    exact packedRow_paper l u D same p tree v keys rows J x j
  have corner (e : Fin 2) (j : Fin p.slaved) :
      read (((f.address.corner e (if f.address.radial then 2 else 0)).map (packedVector p tree idx)).getD
          ((partRow P p.slaved false none none).pipeMaps (singletonRow p.slaved))) v (vecCoord j) =
        (W).cornerRow J b.1 q.mode ((normalLayout R₀ J b).segEnd q.side e) q.velocityComponent j := by
    rw [← component, g.corner]
    cases h : (normalLayout R₀ J b).segEnd q.side e with
    | none =>
      simp [RowEntry.cornerRow, singletonRow_at, partRow_at, partVec]
      rfl
    | some c =>
      simpa only [h, RowEntry.cornerRow, Option.map_some, Option.getD_some, NormalChoice.cornerSource] using
        packed (q.cornerSource c q.velocityComponent) j
  have degreeRow (c : Fin 3) (j : Fin p.slaved) :
      read (packedVector p tree idx (f.address.velocity f.address.degree.castSucc c)) v (vecCoord j) =
        (W).velRow J b.1 q.mode q.side c q.degree j := by
    rw [← g.velocity]
    unfold RowEntry.velRow
    rw [dite_eq_left (show q.degree.val < (normalLayout R₀ J b).degSide + 2 from q.degree.castSucc.isLt)]
    exact packed (q.degreeSource c) j
  apply NormalResidualTables.ext
  · funext o
    rw [← vec_eta o]
    exact packed b (o 0)
  · funext o
    rw [← vec_eta o]
    exact degreeRow 0 (o 0)
  · funext o
    rw [← vec_eta o]
    exact degreeRow 1 (o 0)
  · funext o
    rw [← vec_eta o]
    exact corner 1 (o 0)
  · funext o
    rw [← vec_eta o]
    exact corner 0 (o 0)
  · funext o
    change Coord [degree + 1, p.slaved] at o
    rw [← pair_eta o]
    change read (packedRows p tree idx (f.address.rows f.bound).vel) v
      (pairCoord (o 0) (o 1)) = _
    refine (packedRows_at p tree v idx (f.address.rows f.bound).vel (o 0) (o 1)).trans ?_
    let x := q.momentSource g.bound (o 0) q.velocityComponent
    have address : (f.address.rows f.bound).vel (o 0) = atDatum x := by
      change f.address.velocity ((o 0).castLE f.bound) (if f.address.radial then 2 else 0) = _
      rw [← component]
      exact (g.moment (o 0) q.velocityComponent).symm
    rw [address]
    refine (packedRow_at p tree v idx (atDatum x) (o 1)).symm.trans ?_
    change _ = (W).velRow J b.1 q.mode q.side q.velocityComponent (o 0).val (o 1)
    unfold RowEntry.velRow
    rw [dite_eq_left (show (o 0).val < (normalLayout R₀ J b).degSide + 2 from
      ((o 0).castLE g.bound).isLt)]
    exact packedRow_paper l u D same p tree v keys rows J x (o 1)
  · funext o
    change Coord [degree + 1] at o
    change read coef₀ v o = extend (fun j => read coef₀ v (vecCoord j)) (o 0).val
    exact (congrArg (read coef₀ v) (vec_eta o).symm).trans (extend_at (fun j => read coef₀ v (vecCoord j)) (o 0)).symm
  · simpa only [normalTables, NormalPlan.sources, g.face, NormalPlan.face] using scalars.1
  · simpa only [normalTables, NormalPlan.sources, g.azimuth_eq] using scalars.2.1
  · simpa only [normalTables, NormalPlan.sources, g.face, NormalPlan.face] using scalars.2.2.1
  · simpa only [normalTables, NormalPlan.sources, g.face, NormalPlan.face] using scalars.2.2.2.1
  · simpa only [normalTables, NormalPlan.sources, g.face, NormalPlan.face, g.degree_eq, testDegreeVal] using scalars.2.2.2.2.1
  · simpa only [normalTables, NormalPlan.sources, g.face, NormalPlan.face, g.degree_eq, testDegreeVal] using scalars.2.2.2.2.2

set_option maxHeartbeats 550000 in
private theorem normalAccounted_of_facts
    (valid : IsCellModeLayouts (D₀).azimuthOrder (D₀).mesh J ((R₀).layouts J))
    (facts : f.Passed z cell tree coef₀ v) : (W).Accounted J b := by
  obtain ⟨q, g⟩ := normalLinks cell v D same J b f
  have reason : (W).reason J b = .normal pcoef₀ degree :=
    Code.normal_of_tag (T := TreeCandidate.decode s₀ raw) (m idx (atDatum b)) v b
      (atDatum).symm (relationEquiv l u D same J b) keys.dictionary (Equiv.refl _) tag
  have layout := valid.layout_valid b.1.1 b.1.2
  apply accounted_normal_of_checks W q (Equiv.refl (Fin p.slaved)) pcoef₀ degree reason layout
    (normalIndices z cell tree m v D same keys J b f tag q g facts)
  · rw [g.radial, g.degree_eq, g.face]
    exact facts.poly
  · rw [g.radial, ← normalTables_link z cell tree m v D same keys J b f tag q g facts]
    exact facts.row

/-- A passing normal reason uses the installed tree rows, physical face and checked ranks. -/
theorem normalAccounted_of_passes (f : NormalPlan P shift idx (atDatum b) degree)
    (tag : z.reason idx (atDatum b) = .normal degree)
    (valid : IsCellModeLayouts (D₀).azimuthOrder (D₀).mesh J ((R₀).layouts J))
    (mesh : IsCellMesh (l.toLayout.mesh u))
    (pass : ∀ r ∈ f.regions z cell tree (Code.normalCoefficients (m idx (atDatum b)) tag),
      ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    (W).Accounted J b :=
  normalAccounted_of_facts z cell tree m v D same keys J b f tag valid (normalPassed f z cell tree _ v mesh pass)

end
end AlpogeBuckmaster.Translation.TreeRowNative
