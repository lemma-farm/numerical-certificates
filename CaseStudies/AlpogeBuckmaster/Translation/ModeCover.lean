import Auxiliary.ModeCover
import Translation.ModeCoverGeometry
import Auxiliary.ModeCoverLabelReplay
import Auxiliary.ModeCoverMeasurable

namespace AlpogeBuckmaster.Translation.ModeCover

open NumericalCertificates
open Breakdown Breakdown.CertCell Breakdown.CertCell.TailBand
open Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open MeasureTheory
open ModeCoverLabels

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Parameter (D : CellLayerData k C nE nM) := D.cert.params
abbrev Slack := {ε : ℝ // 0 < ε}

structure PointEntry (nE nM : ℕ) where
  pieces : PieceData nE nM
  charges : EntryCharges
  shift : Plane → ℝ

structure FarEntry (nE nM : ℕ) where
  shape : Shape
  radius : ℝ
  pieces : PieceData nE nM
  inverseSquare : ℝ
  gradient : ℝ
  velocity : ℝ
  cross : ℝ

structure LabelLinks (D : CellLayerData k C nE nM) (s : Layout nE nM) (cls : s.Bucket → C) : Prop where
  positive : 0 < s.azimuth
  azimuth : D.azimuthOrder = s.azimuth
  classification : ∀ q ∈ D.cert.params, ∀ ι,
    (D.pieces q).classOf (labelHarmonic s.azimuth ι) = cls (s.classify ι)
  eps : ∀ q ∈ D.cert.params, ∀ β, ((D.pieces q).epsP β).modes = ↑(s.eps β)
  mu : ∀ q ∈ D.cert.params, ∀ β, ((D.pieces q).muP β).modes = ↑(s.mu β)
  harmonics : ∀ q ∈ D.cert.params, (D.bounds q).harmonics ⊆ s.harmonics

def PointEntry.decode (s : Layout nE nM) (b : s.Bucket) (cls : s.Bucket → C)
    (A : PointEntry nE nM) (Z : Set Plane) : OffModeCondition C nE nM :=
  ⟨s.modes b, Z, A.charges, s.pieceBounds b (cls b) A.pieces, A.shift⟩

def FarEntry.decode (s : Layout nE nM) (b : s.Bucket) (cls : s.Bucket → C)
    (A : FarEntry nE nM) (ec : EntryCharges) : ExteriorCondition C nE nM :=
  ⟨s.modes b, A.shape.region A.radius, ec, s.pieceBounds b (cls b) A.pieces,
    A.inverseSquare, A.gradient, A.velocity, A.cross⟩

def FarEntry.inverseSquareUpper (s : Layout nE nM) (b : s.Bucket) (A : FarEntry nE nM) : ℝ :=
  match A.shape with
  | .ray => rayInverseSquareConst (s.azimuthLow b)
  | .square => 2

def harmonicTable (s : Layout nE nM) : HarmonicTable (Fintype.card s.harmonics) :=
  let e := Fintype.equivFin (↥s.harmonics)
  ⟨fun i => (e.symm i).val, fun _ _ h => e.symm.injective (Subtype.ext h)⟩

theorem harmonicTable_support (s : Layout nE nM) : (harmonicTable s).support = s.harmonics := by
  ext ι
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ((Fintype.equivFin (↥s.harmonics)).symm i).property
  · intro h
    refine Finset.mem_image.mpr ⟨(Fintype.equivFin (↥s.harmonics)) ⟨ι,h⟩,Finset.mem_univ _,?_⟩
    simp [harmonicTable]

abbrev LocalPieces (w : Tensor W) (D : CellLayerData k C nE nM) (s : Layout nE nM)
    (b : s.Bucket) (Z : Set Plane) (d : PieceData nE nM) :=
  ∀ ι, s.representative b = some ι → PieceReplays w D s ι (harmonicTable s) Z d

theorem localPieces_sound (w : Tensor W) (D : CellLayerData k C nE nM) (s : Layout nE nM)
    (b : s.Bucket) (cls : s.Bucket → C) (Z : Set Plane) (d : PieceData nE nM)
    (links : LabelLinks D s cls) (checks : LocalPieces w D s b Z d) (q : Parameter D) :
    (s.pieceBounds b (cls b) d).IsValidOn (D.pieces q) (D.cert.period q) (D.bounds q) s.azimuth (s.modes b) Z := by
  apply s.isValidOn links.positive b cls d (D.pieces q) (D.cert.period q) (D.bounds q) Z
    (links.classification q q.property) (links.eps q q.property) (links.mu q q.property)
    (links.harmonics q q.property)
  intro ι hi
  exact (checks ι hi).sound q (by rw [harmonicTable_support]; exact links.harmonics q q.property)
    (links.eps q q.property) (links.mu q q.property)

def pointCoefficients (D : CellLayerData k C nE nM) (q : Parameter D)
    (B : SetPieceBounds C nE nM) (p : Plane) : PointCoef :=
  B.lowCoef (D.pieces q) (D.bounds q) D.cert.weightFn p

abbrev ChargeInputs (ec : EntryCharges) (mc : ModeCharges) (I : Set Label) (Z : Set Plane) :=
  fun a : I × Z × Slack => chargeCoverageArgs ec mc a.1 a.2.1 a.2.2

theorem charges_of_replay (w : Tensor W) (ec : EntryCharges) (mc : ModeCharges)
    (I : Set Label) (Z : Set Plane)
    (stretch : Replay w (shapes := [[]]) nonneg (fun ε : Slack => scalarArgs [ec.stretchConst, (ε : ℝ)]))
    (checks : Replay w (shapes := [[],[],[],[],[],[]]) chargeCoverage (ChargeInputs ec mc I Z)) :
    ec.Covers mc I Z := by
  refine ⟨nonneg_of_replay w ec.stretchConst stretch, ?_⟩
  intro ι hι p hp
  exact ((chargeCoverage_iff ec mc ι p).1
    (fun ε hε => checks.positive (⟨ι,hι⟩,⟨p,hp⟩,⟨ε,hε⟩))).2

structure PointChecks (w : Tensor W) (D : CellLayerData k C nE nM) (s : Layout nE nM)
    (b : s.Bucket) (cls : s.Bucket → C) (A : PointEntry nE nM) (mc : ModeCharges)
    (Z : Set Plane) where
  pieces : LocalPieces w D s b Z A.pieces
  stretch : Replay w (shapes := [[]]) nonneg (fun ε : Slack => scalarArgs [A.charges.stretchConst, (ε : ℝ)])
  charges : Replay w (shapes := [[],[],[],[],[],[]]) chargeCoverage (ChargeInputs A.charges mc (s.modes b) Z)
  point : Replay w (shapes := [[],[],[],[],[]]) chargedPointTest (fun a : Parameter D × Z × Slack =>
    chargedPointArgs (pointCoefficients D a.1 (s.pieceBounds b (cls b) A.pieces) a.2.1)
      A.charges a.2.1 (s.azimuthLow b) (A.shift a.2.1) a.2.2)

theorem PointChecks.sound (w : Tensor W) (D : CellLayerData k C nE nM)
    (s : Layout nE nM) (b : s.Bucket) (cls : s.Bucket → C) (A : PointEntry nE nM)
    (mc : ModeCharges) (Z : Set Plane) (links : LabelLinks D s cls) (checks : PointChecks w D s b cls A mc Z)
    (region_sub : Z ⊆ halfPlane) (measurable : MeasurableSet Z) (q : Parameter D) :
    IsOffModeCondition (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn mc
      D.azimuthOrder (A.decode s b cls Z) := by
  rw [links.azimuth]
  refine ⟨localPieces_sound w D s b cls Z A.pieces links checks.pieces q, region_sub, measurable,
    charges_of_replay w A.charges mc (s.modes b) Z checks.stretch checks.charges, ?_⟩
  intro p hp
  apply (chargedPoint_iff (pointCoefficients D q (s.pieceBounds b (cls b) A.pieces) p)
    A.charges p (s.azimuthLow b) (A.shift p)).1
  exact fun ε hε => checks.point.positive (q,⟨p,hp⟩,⟨ε,hε⟩)

structure GeometryReplay (w : Tensor W) (shape : Shape) (radius : ℝ)
    (M : Breakdown.CertCell.CellMesh) where
  cells : ℕ
  layout : CellMesh.Layout cells
  walls : TensorMap [W] [CellMesh.Data cells]
  cutoff : TensorMap [W] [R0]
  mesh_eq : CellMesh.decodeMesh layout ((walls.eval (.cons w .nil)).get .here) = M
  radius_eq : Shape.readRadius cutoff w = radius
  checks : ∀ q, (shape.geometryCertificate walls cutoff).premise.Mem w q →
    (shape.geometryCertificate walls cutoff).conclusion.Mem w q

theorem GeometryReplay.sound {w : Tensor W} {shape : Shape} {radius : ℝ}
    {M : Breakdown.CertCell.CellMesh} (g : GeometryReplay w shape radius M) :
    0 < radius ∧ shape.MeshFits radius M := by
  have h := Shape.geometry_of_witness shape g.layout g.walls g.cutoff ⟨w,g.checks⟩
  simpa only [g.mesh_eq,g.radius_eq] using h

structure FarChecks (w : Tensor W) (D : CellLayerData k C nE nM) (s : Layout nE nM)
    (b : s.Bucket) (cls : s.Bucket → C) (A : FarEntry nE nM) (ec : EntryCharges) where
  pieces : LocalPieces w D s b (A.shape.region A.radius) A.pieces
  geometry : GeometryReplay w A.shape A.radius D.mesh
  square_axial : A.shape = .square → s.isAxial b = true
  budget : Replay w (shapes := [[],[],[],[],[]]) exteriorBudget (fun ε : Slack =>
    exteriorBudgetArgs A.inverseSquare A.gradient A.velocity (A.inverseSquareUpper s b) A.cross ε)
  point : Replay w (shapes := [[],[],[],[]]) chargedExteriorPoint (fun a : Parameter D × A.shape.region A.radius × Slack =>
    chargedExteriorArgs (pointCoefficients D a.1 (s.pieceBounds b (cls b) A.pieces) a.2.1)
      ec a.2.1 (s.azimuthLow b) A.gradient A.velocity A.cross a.2.2)

theorem FarChecks.sound (w : Tensor W) (D : CellLayerData k C nE nM)
    (s : Layout nE nM) (b : s.Bucket) (cls : s.Bucket → C) (A : FarEntry nE nM)
    (ec : EntryCharges) (links : LabelLinks D s cls) (checks : FarChecks w D s b cls A ec)
    (charges : ec.Covers (D.charges none) (s.modes b) (A.shape.region A.radius)) (q : Parameter D) :
    IsExteriorCondition (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges none)
      D.azimuthOrder (A.decode s b cls ec) := by
  rw [links.azimuth]
  obtain ⟨hv,hx,hu,ht,hi⟩ :=
    (exteriorBudget_iff A.inverseSquare A.gradient A.velocity (A.inverseSquareUpper s b) A.cross).1
      (fun ε hε => checks.budget.positive ⟨ε,hε⟩)
  have hp (p : A.shape.region A.radius) := (chargedExterior_iff (pointCoefficients D q (s.pieceBounds b (cls b) A.pieces) p)
    ec p (s.azimuthLow b) A.gradient A.velocity A.cross).1
    (fun ε hε => checks.point.positive (q,p,⟨ε,hε⟩))
  refine ⟨localPieces_sound w D s b cls _ A.pieces links checks.pieces q, ?_, hi, charges,
      fun p h => (hp ⟨p,h⟩).1, fun p h => (hp ⟨p,h⟩).2.1,
      fun p h => (hp ⟨p,h⟩).2.2.1, fun p h => (hp ⟨p,h⟩).2.2.2, hv, hx, ht⟩
  cases h : A.shape with
  | ray =>
    left
    exact ⟨fun _ => A.radius, A.radius,A.radius,Shape.constant_isDirectionRadius checks.geometry.sound.1,
      by simp [FarEntry.decode,h,Shape.region], by
        change A.inverseSquare ≤ rayInverseSquareConst (s.azimuthLow b)
        simpa only [FarEntry.inverseSquareUpper,h] using hu⟩
  | square =>
    right
    exact ⟨A.radius,checks.geometry.sound.1, by simp [FarEntry.decode,h,Shape.region],
      by simpa [FarEntry.inverseSquareUpper,FarEntry.decode,h] using hu,
      fun ι hm => s.azimuth_eq_zero b ι hm (checks.square_axial h)⟩

def offRegion (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) : Set Plane :=
  (D.mesh.box K).rect ∩ halfPlane

abbrev OffIndex (D : CellLayerData k C nE nM) (s : Layout nE nM) :=
  Fin D.mesh.count × s.Bucket

def offIndex (D : CellLayerData k C nE nM) (s : Layout nE nM) :=
  Fintype.equivFin (OffIndex D s)

def offCover (D : CellLayerData k C nE nM) (s : Layout nE nM) (cls : s.Bucket → C)
    (A : Fin D.mesh.count → s.Bucket → PointEntry nE nM) : Assembly.OffModeCover D where
  count := Fintype.card (OffIndex D s)
  conditions j := let (K,b) := (offIndex D s).symm j; (A K b).decode s b cls (offRegion D K)
  choose K ι := {(offIndex D s) (K,s.classify ι)}

theorem offCover_sound (w : Tensor W) (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)
    (s : Layout nE nM) (cls : s.Bucket → C)
    (A : Fin D.mesh.count → s.Bucket → PointEntry nE nM)
    (links : LabelLinks D s cls)
    (checks : ∀ K b, (∃ ι ∉ D.mesh.resolved K, s.classify ι = b) →
      PointChecks w D s b cls (A K b) (D.charges (some K)) (offRegion D K))
    (dominance : ∀ K b, Replay w (shapes := [[],[],[],[]]) chargeDominance
      (fun a : { ι : s.modes b // ι.val ∉ D.mesh.resolved K } × offRegion D K × Slack =>
        chargeDominanceArgs (R.entryCharges K a.1.val.val) (A K b).charges a.2.1 a.2.2)) :
    Assembly.IsOffModeCover D R (offCover D s cls A) := by
  constructor
  · intro q hq K ι hι j hj
    have eq := Finset.mem_singleton.mp hj
    subst j
    simpa [offCover] using (checks K (s.classify ι) ⟨ι,hι,rfl⟩).sound w D s (s.classify ι) cls
      (A K (s.classify ι)) (D.charges (some K)) (offRegion D K) links Set.inter_subset_right
      ((Shape.cell_measurable (D.mesh.box K)).inter Shape.halfPlane_measurable) ⟨q,hq⟩
  · intro K ι _ j hj
    have eq := Finset.mem_singleton.mp hj
    subst j
    simp [offCover, PointEntry.decode]
  · intro K ι _ p hp
    refine Set.mem_iUnion.2 ⟨(offIndex D s) (K,s.classify ι), Set.mem_iUnion.2
      ⟨Finset.mem_singleton_self _, ?_⟩⟩
    simpa only [offCover, PointEntry.decode, Equiv.symm_apply_apply] using
      (show p ∈ offRegion D K from hp)
  · intro K ι hι j hj p hp
    have eq := Finset.mem_singleton.mp hj
    subst j
    have hp' : p ∈ offRegion D K := by simpa [offCover, PointEntry.decode] using hp.2
    have h := (chargeDominance_iff (R.entryCharges K ι) (A K (s.classify ι)).charges p).1
      (fun ε hε => (dominance K (s.classify ι)).positive
        (⟨⟨ι,rfl⟩,hι⟩,⟨p,hp'⟩,⟨ε,hε⟩))
    simpa [offCover, PointEntry.decode] using h

structure CompactEntry (nE nM : ℕ) where
  pieces : PieceData nE nM
  shift : Plane → ℝ

def CompactEntry.withCharges (A : CompactEntry nE nM) (ec : EntryCharges) : PointEntry nE nM :=
  ⟨A.pieces,ec,A.shift⟩

def bucketIndex (s : Layout nE nM) := Fintype.equivFin s.Bucket

def exteriorCover (D : CellLayerData k C nE nM) (s : Layout nE nM) (cls : s.Bucket → C)
    (far : s.Bucket → FarEntry nE nM) (compact : s.Bucket → CompactEntry nE nM)
    (ec : EntryCharges) : Assembly.ExteriorCover C nE nM where
  rayCount := Fintype.card s.Bucket
  rayConditions j := let b := (bucketIndex s).symm j; (far b).decode s b cls ec
  pointCount := Fintype.card s.Bucket
  pointConditions j :=
    let b := (bucketIndex s).symm j
    ((compact b).withCharges ec).decode s b cls ((far b).shape.compactRegion (far b).radius D.mesh)
  parts ι := {Sum.inl ((bucketIndex s) (s.classify ι)), Sum.inr ((bucketIndex s) (s.classify ι))}
  charges := ec

private abbrev IntegerScalar : TensorTy := ⟨.int,[]⟩

private def entryEnv (w : Tensor W) (p : Plane) : Tuple Tensor [W,R0,R0] :=
  .cons w (scalarArgs [p.1,p.2])

private def modeEnv (w : Tensor W) (ι : Label) (p : Plane) :
    Tuple Tensor [W,IntegerScalar,IntegerScalar,R0,R0] :=
  .cons w (.cons (fun _ => ι.1) (.cons (fun _ => ι.2) (scalarArgs [p.1,p.2])))

/-- Global charge projections include the boundary and interior extensions,
so their exact evaluator links also prove the required measurability. -/
structure ExteriorChargeProjection (w : Tensor W) (ec : EntryCharges) (mc : ModeCharges) where
  entryMap : TensorMap [W,R0,R0] [R0,R0,R0]
  entry_eq : ∀ p, entryMap.eval (entryEnv w p) =
    scalarArgs [ec.curlCharge p,ec.gradCharge p,ec.velCharge p]
  modeMap : TensorMap [W,IntegerScalar,IntegerScalar,R0,R0] [R0,R0,R0,R0]
  mode_eq : ∀ ι p, modeMap.eval (modeEnv w ι p) =
    scalarArgs [mc.curl ι p,mc.product ι p,mc.gradient ι p,mc.length ι p]

theorem ExteriorChargeProjection.measurable (w : Tensor W) (ec : EntryCharges) (mc : ModeCharges)
    (data : ExteriorChargeProjection w ec mc) :
    Measurable ec.curlCharge ∧ Measurable ec.gradCharge ∧ Measurable ec.velCharge ∧
      ∀ ι, Measurable (mc.curl ι) ∧ Measurable (mc.product ι) ∧
        Measurable (mc.gradient ι) ∧ Measurable (mc.length ι) := by
  let u : Coord [] := fun j => Fin.elim0 j
  have entry (i : Slot [R0,R0,R0] R0) :
      Measurable fun p : Plane =>
        (scalarArgs [ec.curlCharge p,ec.gradCharge p,ec.velCharge p]).get i u := by
    simp_rw [← data.entry_eq]
    apply data.entryMap.measurable_eval_at
    intro t j a
    rcases j with _ | j
    · exact measurable_const
    rcases j with _ | j
    · exact measurable_fst
    rcases j with _ | j
    · exact measurable_snd
    nomatch j
  have mode (ι : Label) (i : Slot [R0,R0,R0,R0] R0) :
      Measurable fun p : Plane =>
        (scalarArgs [mc.curl ι p,mc.product ι p,mc.gradient ι p,mc.length ι p]).get i u := by
    simp_rw [← data.mode_eq]
    apply data.modeMap.measurable_eval_at
    intro t j a
    rcases j with _ | j
    · exact measurable_const
    rcases j with _ | j
    · exact measurable_const
    rcases j with _ | j
    · exact measurable_const
    rcases j with _ | j
    · exact measurable_fst
    rcases j with _ | j
    · exact measurable_snd
    nomatch j
  exact ⟨entry .here,entry (.next .here),entry (.next (.next .here)),
    fun ι => ⟨mode ι .here, mode ι (.next .here), mode ι (.next (.next .here)),
      mode ι (.next (.next (.next .here)))⟩⟩

structure ExteriorChargeChecks (w : Tensor W) (D : CellLayerData k C nE nM)
    (ec : EntryCharges) (cap : ℝ) where
  stretch : Replay w (shapes := [[]]) nonneg (fun ε : Slack => scalarArgs [ec.stretchConst, (ε : ℝ)])
  coverage : Replay w (shapes := [[],[],[],[],[],[]]) chargeCoverage (ChargeInputs ec (D.charges none) Set.univ (D.mesh.exterior ∩ halfPlane))
  entry : Replay w (shapes := [[],[],[],[],[],[],[]]) chargeSignsAndBounds (fun a : Plane × Slack => chargeSignsAndBoundsArgs cap ec a.1 a.2)
  modes : Replay w (shapes := [[],[],[],[],[]]) chargeBounds (fun a : Label × ((D.mesh.exterior ∩ halfPlane : Set Plane) × Slack) =>
    chargeBoundsArgs cap (D.charges none) a.1 a.2.1 a.2.2)
  projection : ExteriorChargeProjection w ec (D.charges none)

theorem exteriorCover_sound (w : Tensor W) (D : CellLayerData k C nE nM)
    (s : Layout nE nM) (cls : s.Bucket → C) (links : LabelLinks D s cls)
    (far : s.Bucket → FarEntry nE nM) (compact : s.Bucket → CompactEntry nE nM) (ec : EntryCharges)
    (farChecks : ∀ b, FarChecks w D s b cls (far b) ec)
    (pointChecks : ∀ b, PointChecks w D s b cls ((compact b).withCharges ec) (D.charges none)
      ((far b).shape.compactRegion (far b).radius D.mesh))
    (cap : ℝ) (chargeChecks : ExteriorChargeChecks w D ec cap) :
    Assembly.IsExteriorCover D (exteriorCover D s cls far compact ec) := by
  have far_sub (b : s.Bucket) :
      (far b).shape.region (far b).radius ⊆ D.mesh.exterior ∩ halfPlane :=
    Shape.region_subset_exterior (farChecks b).geometry.sound.2 (farChecks b).geometry.sound.1
  have global_cover := charges_of_replay w ec (D.charges none) Set.univ _
    chargeChecks.stretch chargeChecks.coverage
  have entry (p : Plane) := (chargeSignsAndBounds_iff cap ec p).1
    (fun ε hε => chargeChecks.entry.positive (p,⟨ε,hε⟩))
  have parts (ι : Label) (a : Fin (Fintype.card s.Bucket) ⊕ Fin (Fintype.card s.Bucket))
      (ha : a ∈ (exteriorCover D s cls far compact ec).parts ι) :
      a = Sum.inl ((bucketIndex s) (s.classify ι)) ∨ a = Sum.inr ((bucketIndex s) (s.classify ι)) := by
    change a ∈ insert (Sum.inl ((bucketIndex s) (s.classify ι)))
      ({Sum.inr ((bucketIndex s) (s.classify ι))} : Finset _) at ha
    exact (Finset.mem_insert.mp ha).imp id Finset.mem_singleton.mp
  constructor
  · intro q hq i
    let b := (bucketIndex s).symm i
    exact (farChecks b).sound w D s b cls (far b) ec links
      ⟨global_cover.1, fun ι _ p hp => global_cover.2 ι (Set.mem_univ ι) p (far_sub b hp)⟩ ⟨q,hq⟩
  · intro q hq j
    let b := (bucketIndex s).symm j
    exact (pointChecks b).sound w D s b cls ((compact b).withCharges ec) (D.charges none) _
      links (fun _ hp => hp.1.2) ((far b).shape.compactRegion_measurable _ _) ⟨q,hq⟩
  · intro i
    rfl
  · intro j
    rfl
  · intro ι a ha
    rcases parts ι a ha with rfl | rfl <;>
      simp [exteriorCover, Assembly.ExteriorCover.modes, FarEntry.decode, PointEntry.decode]
  · exact global_cover
  · exact fun p => (entry p).1
  · intro ι p hp
    have h := (far (s.classify ι)).shape.exterior_cover (far (s.classify ι)).radius D.mesh hp
    rcases h with h | h
    · refine Set.mem_iUnion.2 ⟨Sum.inl ((bucketIndex s) (s.classify ι)), Set.mem_iUnion.2
        ⟨Finset.mem_insert_self _ _, ?_⟩⟩
      simpa only [exteriorCover, Assembly.ExteriorCover.region, FarEntry.decode, Equiv.symm_apply_apply] using h
    · refine Set.mem_iUnion.2 ⟨Sum.inr ((bucketIndex s) (s.classify ι)), Set.mem_iUnion.2
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩⟩
      simpa only [exteriorCover, Assembly.ExteriorCover.region, PointEntry.decode, Equiv.symm_apply_apply] using h
  · intro ι a ha b hb hab
    have hd := Set.disjoint_iff_inter_eq_empty.mp
      ((far (s.classify ι)).shape.regions_disjoint (far (s.classify ι)).radius D.mesh)
    rcases parts ι a ha with rfl | rfl <;> rcases parts ι b hb with rfl | rfl
    · exact (hab rfl).elim
    · simp [exteriorCover, Assembly.ExteriorCover.region, FarEntry.decode, PointEntry.decode, hd]
    · rw [Set.inter_comm]
      simp [exteriorCover, Assembly.ExteriorCover.region, FarEntry.decode, PointEntry.decode, hd]
    · exact (hab rfl).elim
  · intro ι a ha
    rcases parts ι a ha with rfl | rfl
    · simpa [exteriorCover, Assembly.ExteriorCover.region, FarEntry.decode] using far_sub (s.classify ι)
    · simp only [exteriorCover, Assembly.ExteriorCover.region, Equiv.symm_apply_apply, PointEntry.decode]
      exact (far (s.classify ι)).shape.compactRegion_subset _ _
  · rintro (i | j)
    · exact (far ((bucketIndex s).symm i)).shape.region_measurable _
    · exact (far ((bucketIndex s).symm j)).shape.compactRegion_measurable _ _
  · exact chargeChecks.projection.measurable w ec (D.charges none)
  · refine ⟨cap, fun p hp => ⟨(entry p).2.1,(entry p).2.2.1,(entry p).2.2.2.1,(entry p).2.2.2.2,?_⟩⟩
    intro ι
    exact (chargeBounds_iff cap (D.charges none) ι p).1
      (fun ε hε => chargeChecks.modes.positive (ι,⟨p,hp⟩,⟨ε,hε⟩))

end
end AlpogeBuckmaster.Translation.ModeCover
