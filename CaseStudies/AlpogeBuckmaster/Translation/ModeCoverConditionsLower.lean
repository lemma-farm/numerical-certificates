import Translation.ChargedCoverReplay

namespace AlpogeBuckmaster.Translation.ModeCover

open NumericalCertificates Breakdown.CertCell Breakdown.CertCell.TailBand
open Breakdown.CertCell.CellCalculus ModeCoverLabels
open MeasureTheory
noncomputable section

theorem pointCondition_of_lower (w : Tensor W) (D : CellLayerData k C e m) (s : Layout e m)
    (b : s.Bucket) (cls : s.Bucket → C) (A : PointEntry e m) (mc : ModeCharges) (Z : Set Plane)
    (links : LabelLinks D s cls) (pieces : LocalPieces w D s b Z A.pieces)
    (region_sub : Z ⊆ halfPlane) (measurable : MeasurableSet Z)
    (cover : A.charges.Covers mc (s.modes b) Z) (q : Parameter D)
    (test : ∀ p ∈ Z, ((pointCoefficients D q (s.pieceBounds b (cls b) A.pieces) p).charged A.charges p).PassesTest (s.azimuthLow b) p.1 (A.shift p)) :
    IsOffModeCondition (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn mc D.azimuthOrder
      (A.decode s b cls Z) := by
  rw [links.azimuth]
  exact ⟨localPieces_sound w D s b cls Z A.pieces links pieces q, region_sub, measurable, cover, test⟩

theorem farCondition_of_lower (w : Tensor W) (D : CellLayerData k C e m) (s : Layout e m)
    (b : s.Bucket) (cls : s.Bucket → C) (A : FarEntry e m) (ec : EntryCharges)
    (links : LabelLinks D s cls) (pieces : LocalPieces w D s b (A.shape.region A.radius) A.pieces)
    (geometry : 0 < A.radius) (square_axial : A.shape = .square → s.isAxial b = true)
    (cover : ec.Covers (D.charges none) (s.modes b) (A.shape.region A.radius))
    (budget : 0 ≤ A.velocity ∧ 0 ≤ A.cross ∧ A.inverseSquare ≤ A.inverseSquareUpper s b ∧
      A.velocity/A.inverseSquare + A.cross/Real.sqrt A.inverseSquare ≤ A.gradient ∧ 0 < A.inverseSquare)
    (q : Parameter D)
    (test : ∀ p ∈ A.shape.region A.radius,
      let a := (pointCoefficients D q (s.pieceBounds b (cls b) A.pieces) p).charged ec p
      0 ≤ a.hess ∧ A.gradient ≤ a.gradFloor (s.azimuthLow b) p.1 ∧
        planeRadius p^2*max (-a.vel) 0 ≤ A.velocity ∧ planeRadius p*a.cross ≤ A.cross) :
    IsExteriorCondition (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
      (D.charges none) D.azimuthOrder (A.decode s b cls ec) := by
  rw [links.azimuth]
  obtain ⟨hv,hx,hu,ht,hi⟩ := budget
  refine ⟨localPieces_sound w D s b cls _ A.pieces links pieces q, ?_, hi, cover,
      fun p h => (test p h).1, fun p h => (test p h).2.1,
      fun p h => (test p h).2.2.1, fun p h => (test p h).2.2.2, hv,hx,ht⟩
  cases h : A.shape with
  | ray =>
    left
    exact ⟨fun _ => A.radius,A.radius,A.radius,Shape.constant_isDirectionRadius geometry,
      by simp [FarEntry.decode,h,Shape.region], by
        change A.inverseSquare ≤ rayInverseSquareConst (s.azimuthLow b)
        simpa only [FarEntry.inverseSquareUpper,h] using hu⟩
  | square =>
    right
    exact ⟨A.radius,geometry,by simp [FarEntry.decode,h,Shape.region],
      by simpa [FarEntry.inverseSquareUpper,FarEntry.decode,h] using hu,
      fun ι hm => s.azimuth_eq_zero b ι hm (square_axial h)⟩

/-- All cells in the same bucket may use the same packed charge row. The
off-mode cover then satisfies its entry dominance with equality. -/
theorem offCover_sound_of_equal_charges (D : CellLayerData k C e m) (R : CellCalculusEntry D)
    (s : Layout e m) (cls : s.Bucket → C) (A : Fin D.mesh.count → s.Bucket → PointEntry e m)
    (valid : ∀ K ι, ι ∉ D.mesh.resolved K → ∀ q : Parameter D,
      IsOffModeCondition (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges (some K))
        D.azimuthOrder ((A K (s.classify ι)).decode s (s.classify ι) cls (offRegion D K)))
    (charges : ∀ K ι, ι ∉ D.mesh.resolved K → R.entryCharges K ι = (A K (s.classify ι)).charges) :
    Assembly.IsOffModeCover D R (offCover D s cls A) := by
  constructor
  · intro q hq K ι hi j hj
    obtain rfl := Finset.mem_singleton.mp hj
    simpa [offCover] using valid K ι hi ⟨q,hq⟩
  · intro K ι _ j hj
    obtain rfl := Finset.mem_singleton.mp hj
    simp [offCover,PointEntry.decode]
  · intro K ι _ p hp
    refine Set.mem_iUnion.2 ⟨(offIndex D s) (K,s.classify ι),Set.mem_iUnion.2
      ⟨Finset.mem_singleton_self _,?_⟩⟩
    simpa only [offCover,PointEntry.decode,Equiv.symm_apply_apply] using
      (show p ∈ offRegion D K from hp)
  · intro K ι hi j hj p _
    obtain rfl := Finset.mem_singleton.mp hj
    simp [offCover,PointEntry.decode,charges K ι hi]

/-- Assemble the rays and compact tiles after the charged lower samples
have been transported to the exact paper coefficients. -/
theorem exteriorCover_sound_of_conditions (w : Tensor W) (D : CellLayerData k C e m)
    (s : Layout e m) (cls : s.Bucket → C)
    (far : s.Bucket → FarEntry e m) (compact : s.Bucket → CompactEntry e m) (ec : EntryCharges)
    (far_sub : ∀ b, (far b).shape.region (far b).radius ⊆ D.mesh.exterior ∩ halfPlane)
    (far_valid : ∀ b (q : Parameter D),
      IsExteriorCondition (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
        (D.charges none) D.azimuthOrder ((far b).decode s b cls ec))
    (compact_valid : ∀ b (q : Parameter D),
      IsOffModeCondition (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn (D.charges none)
        D.azimuthOrder (((compact b).withCharges ec).decode s b cls
          ((far b).shape.compactRegion (far b).radius D.mesh)))
    (cap : ℝ)
    (global_cover : ec.Covers (D.charges none) Set.univ (D.mesh.exterior ∩ halfPlane))
    (entry : ∀ p, (0 ≤ ec.curlCharge p ∧ 0 ≤ ec.gradCharge p ∧ 0 ≤ ec.velCharge p) ∧
      |ec.curlCharge p| ≤ cap ∧ |ec.gradCharge p| ≤ cap ∧ |ec.velCharge p| ≤ cap ∧ |ec.stretchConst| ≤ cap)
    (mode : ∀ (ι : Label) (p : Plane), p ∈ D.mesh.exterior ∩ halfPlane →
      let mc := D.charges none
      |mc.curl ι p| ≤ cap ∧ |mc.product ι p| ≤ cap ∧ |mc.gradient ι p| ≤ cap ∧
      mc.gradient ι p * mc.length ι p ≤ cap ∧ mc.gradient ι p * (mc.length ι p)⁻¹ ≤ cap)
    (projection : ExteriorChargeProjection w ec (D.charges none)) :
    Assembly.IsExteriorCover D (exteriorCover D s cls far compact ec) := by
  have parts (ι : Label) (a : Fin (Fintype.card s.Bucket) ⊕ Fin (Fintype.card s.Bucket))
      (ha : a ∈ (exteriorCover D s cls far compact ec).parts ι) :
      a = Sum.inl ((bucketIndex s) (s.classify ι)) ∨ a = Sum.inr ((bucketIndex s) (s.classify ι)) := by
    change a ∈ insert (Sum.inl ((bucketIndex s) (s.classify ι)))
      ({Sum.inr ((bucketIndex s) (s.classify ι))} : Finset _) at ha
    exact (Finset.mem_insert.mp ha).imp id Finset.mem_singleton.mp
  constructor
  · intro q hq i
    exact far_valid _ ⟨q,hq⟩
  · intro q hq j
    exact compact_valid _ ⟨q,hq⟩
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
  · exact projection.measurable w ec (D.charges none)
  · refine ⟨cap, fun p hp => ⟨(entry p).2.1,(entry p).2.2.1,(entry p).2.2.2.1,(entry p).2.2.2.2,?_⟩⟩
    intro ι
    exact mode ι p hp

end
end AlpogeBuckmaster.Translation.ModeCover
