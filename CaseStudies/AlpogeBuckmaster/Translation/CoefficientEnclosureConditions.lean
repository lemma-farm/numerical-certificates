import Auxiliary.CoefficientEnclosureChecks
import Translation.CoefficientEnclosureLabels
import Translation.CoefficientEnclosureDerivatives
import Translation.ModeCover

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure

open Breakdown.CertCell Breakdown.CertCell.TailBand NumericalCertificates
open ModeCover ModeCoverLabels

noncomputable section

abbrev ResolvedLabel (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) :=
  {ι : Label // ι ∈ D.mesh.resolved K ∪ D.mesh.band K}

abbrev CellIndex (D : CellLayerData k C nE nM) (s : Layout nE nM) :=
  {i : OffIndex D s // ∃ ι ∉ D.mesh.resolved i.1 ∪ D.mesh.band i.1, s.classify ι = i.2}

instance (D : CellLayerData k C nE nM) (s : Layout nE nM) : Fintype (CellIndex D s) :=
  Fintype.ofFinite _

abbrev CoverIndex (D : CellLayerData k C nE nM) (s : Layout nE nM) :=
  CellIndex D s ⊕ (s.Bucket ⊕ s.Bucket)

structure CoverData (D : CellLayerData k C nE nM) (s : Layout nE nM) where
  cell : Fin D.mesh.count → s.Bucket → PieceData nE nM
  far : s.Bucket → FarEntry nE nM
  compact : s.Bucket → CompactEntry nE nM
  floor : ℝ
  resolvedLow : ∀ K, ResolvedLabel D K → ModeCoefficients
  resolvedFloor : ℝ

namespace CoverData

variable {D : CellLayerData k C nE nM} {s : Layout nE nM} (A : CoverData D s)

def bucket : CoverIndex D s → s.Bucket
  | .inl i => i.val.2
  | .inr (.inl b) | .inr (.inr b) => b

def region : CoverIndex D s → Set Plane
  | .inl i => offRegion D i.val.1
  | .inr (.inl b) => (A.far b).shape.region (A.far b).radius
  | .inr (.inr b) => (A.far b).shape.compactRegion (A.far b).radius D.mesh

def pieces : CoverIndex D s → PieceData nE nM
  | .inl i => A.cell i.val.1 i.val.2
  | .inr (.inl b) => (A.far b).pieces
  | .inr (.inr b) => (A.compact b).pieces

def bounds (cls : s.Bucket → C) (i : CoverIndex D s) : SetPieceBounds C nE nM :=
  s.pieceBounds (bucket i) (cls (bucket i)) (A.pieces i)

def resolvedLowAt (j : ℕ) (ι : Label) : ModeCoefficients :=
  if hj : j < D.mesh.count then
    if hi : ι ∈ D.mesh.resolved ⟨j,hj⟩ ∪ D.mesh.band ⟨j,hj⟩ then
      A.resolvedLow ⟨j,hj⟩ ⟨ι,hi⟩
    else ⟨0,0,0,0,0⟩
  else ⟨0,0,0,0,0⟩

@[simp] theorem resolvedLowAt_eq (K : Fin D.mesh.count) (ι : ResolvedLabel D K) :
    A.resolvedLowAt K ι = A.resolvedLow K ι := by
  simp [resolvedLowAt, K.isLt, ι.property]

def index := Fintype.equivFin (CoverIndex D s)

def decode (cls : s.Bucket → C) : CoefficientEntry C nE nM where
  count := Fintype.card (CoverIndex D s)
  entry j := A.bounds cls (index.symm j)
  modes j := s.modes (bucket (index.symm j : CoverIndex D s))
  region j := A.region (index.symm j)
  floor := A.floor
  resolvedLow := A.resolvedLowAt
  resolvedFloor := A.resolvedFloor

theorem covers (cls : s.Bucket → C) (ι : Label) (p : Plane) (hp : p ∈ halfPlane)
    (off : ∀ K, p ∈ (D.mesh.box K).rect → ι ∉ D.mesh.resolved K ∧ ι ∉ D.mesh.band K) :
    ∃ j, ι ∈ (A.decode cls).modes j ∧ p ∈ (A.decode cls).region j := by
  let b := s.classify ι
  have select (i : CoverIndex D s) (hi : bucket i = b) (hr : p ∈ A.region i) :
      ∃ j, ι ∈ (A.decode cls).modes j ∧ p ∈ (A.decode cls).region j := by
    refine ⟨index i, ?_⟩
    simpa only [decode, Equiv.symm_apply_apply, hi] using
      (show ι ∈ s.modes b ∧ p ∈ A.region i from ⟨rfl, hr⟩)
  by_cases h : p ∈ D.mesh.region
  · obtain ⟨K, hK⟩ := Set.mem_iUnion.mp h
    have hι : ι ∉ D.mesh.resolved K ∪ D.mesh.band K := by
      simpa only [Finset.mem_union, not_or] using off K hK
    exact select (.inl ⟨(K,b), ι,hι,rfl⟩) rfl ⟨hK,hp⟩
  · have hr : 0 < p.1 := hp.1
    have hz : 0 < p.2 := hp.2
    have exterior : p ∈ D.mesh.exterior ∩ halfPlane :=
      ⟨⟨⟨Set.mem_Ici.mpr hr.le,Set.mem_Ici.mpr hz.le⟩,h⟩,hp⟩
    rcases (A.far b).shape.exterior_cover (A.far b).radius D.mesh exterior with hf | hc
    · exact select (.inr (.inl b)) rfl hf
    · exact select (.inr (.inr b)) rfl hc

end CoverData

/-- Pointwise coefficient samples to which the finite tests are applied. -/
structure CoverSamples (D : CellLayerData k C nE nM) (s : Layout nE nM)
    (A : CoverData D s) where
  floor : ∀ i : CoverIndex D s, Parameter D → A.region i → ModeCoefficients
  resolved : ∀ K, Parameter D → ResolvedLabel D K → (D.mesh.box K).rect → ModeCoefficients

def CoverSamples.exact (D : CellLayerData k C nE nM) (s : Layout nE nM)
    (cls : s.Bucket → C) (A : CoverData D s) : CoverSamples D s A where
  floor i q p := pointModeCoefficients
    (lowCoefficients (A.bounds cls i) (D.pieces q) (D.bounds q) D.cert.weightFn p)
  resolved _ q ι p := (finitePointData s (harmonicTable s) cls (D.pieces q) (D.cert.period q)
    (D.bounds q) D.cert.weightFn ι p).coefficients

structure CoverChecks (w : Tensor W) (D : CellLayerData k C nE nM)
    (s : Layout nE nM) (cls : s.Bucket → C) (A : CoverData D s)
    (samples : CoverSamples D s A := CoverSamples.exact D s cls A) where
  pieces : ∀ i, LocalPieces w D s (CoverData.bucket i) (A.region i) (A.pieces i)
  floor : ∀ i, Replay w (shapes := [[],[],[],[],[]]) floorTest
    (fun a : Parameter D × A.region i × Slack =>
      floorArgs (samples.floor i a.1 a.2.1) a.2.1 A.floor a.2.2)
  resolved : ∀ K, Replay w (shapes := [[],[],[],[],[]]) resolvedTest
    (fun a : Parameter D × ResolvedLabel D K × (D.mesh.box K).rect × Slack =>
      resolvedArgs (A.resolvedLow K a.2.1) (samples.resolved K a.1 a.2.1 a.2.2.1) a.2.2.2)
  resolvedFloor : ∀ K, Replay w (shapes := [[],[],[],[],[]]) floorTest
    (fun a : ResolvedLabel D K × (D.mesh.box K).rect × Slack =>
      floorArgs (A.resolvedLow K a.1) a.2.1 A.resolvedFloor a.2.2)

theorem CoverChecks.sound_lower {w : Tensor W} {D : CellLayerData k C nE nM}
    {s : Layout nE nM} {cls : s.Bucket → C} {A : CoverData D s} {samples : CoverSamples D s A}
    (checks : CoverChecks w D s cls A samples) (links : LabelLinks D s cls)
    (floorLower : ∀ i q p, CoefficientsLE (samples.floor i q p)
      (pointModeCoefficients ((A.bounds cls i).lowCoef (D.pieces q) (D.bounds q) D.cert.weightFn p)))
    (resolvedLower : ∀ K q ι p, CoefficientsLE (samples.resolved K q ι p)
      (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
        D.cert.weightFn D.azimuthOrder ι p)) :
    CoefficientConditions D (A.decode cls) where
  valid := by
    intro q hq j
    rw [links.azimuth]
    let i : CoverIndex D s := CoverData.index.symm j
    exact localPieces_sound w D s (CoverData.bucket i) cls (A.region i) (A.pieces i)
      links (checks.pieces i) ⟨q,hq⟩
  covers := A.covers cls
  floor_bound := by
    intro q hq j p hp
    let i : CoverIndex D s := CoverData.index.symm j
    let a := samples.floor i ⟨q,hq⟩ ⟨p,hp⟩
    have checked := (floorTest_iff a p A.floor).1
      (fun ε hε => (checks.floor i).positive (⟨q,hq⟩,⟨p,hp⟩,⟨ε,hε⟩))
    have lower := floorLower i ⟨q,hq⟩ ⟨p,hp⟩
    exact ⟨checked.1.trans lower.1, checked.2.1.trans lower.2.1,
      checked.2.2.1.trans lower.2.2.1, checked.2.2.2.1.trans lower.2.2.2.1,
      checked.2.2.2.2.trans (mul_le_mul_of_nonneg_left lower.2.2.2.2
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))⟩
  resolved_valid := by
    intro q hq K ι hι p hp
    let l : ResolvedLabel D K := ⟨ι,hι⟩
    let a := samples.resolved K ⟨q,hq⟩ l ⟨p,hp⟩
    rw [show (A.decode cls).resolvedLow K ι = A.resolvedLow K l from A.resolvedLowAt_eq K l]
    have checked : CoefficientsLE (A.resolvedLow K l) a :=
      (resolvedTest_iff (A.resolvedLow K l) a).1
        (fun ε hε => (checks.resolved K).positive (⟨q,hq⟩,l,⟨p,hp⟩,⟨ε,hε⟩))
    exact checked.trans (resolvedLower K ⟨q,hq⟩ l ⟨p,hp⟩)
  resolved_floor := by
    intro K ι hι p hp
    let l : ResolvedLabel D K := ⟨ι,hι⟩
    have h := (floorTest_iff (A.resolvedLow K l) p A.resolvedFloor).1
      (fun ε hε => (checks.resolvedFloor K).positive (l,⟨p,hp⟩,⟨ε,hε⟩))
    have eq : (A.decode cls).resolvedLow K ι = A.resolvedLow K l := A.resolvedLowAt_eq K l
    rw [eq]
    exact h

theorem CoverChecks.sound {w : Tensor W} {D : CellLayerData k C nE nM}
    {s : Layout nE nM} {cls : s.Bucket → C} {A : CoverData D s}
    (checks : CoverChecks w D s cls A) (links : LabelLinks D s cls) :
    CoefficientConditions D (A.decode cls) := by
  apply checks.sound_lower links
  · intro i q p
    change CoefficientsLE (pointModeCoefficients (lowCoefficients _ _ _ _ _)) _
    rw [lowCoefficients_eq]
    exact CoefficientsLE.refl _
  · intro K q ι p
    have hs : (D.bounds q).harmonics ⊆ (harmonicTable s).support := by
      rw [harmonicTable_support]
      exact links.harmonics q q.property
    change CoefficientsLE ((finitePointData s (harmonicTable s) cls (D.pieces q)
      (D.cert.period q) (D.bounds q) D.cert.weightFn ι p).coefficients) _
    rw [links.azimuth, finiteModeCoefficients_eq s (harmonicTable s) cls (D.pieces q)
      (D.cert.period q) (D.bounds q) D.cert.weightFn ι p hs
      (links.classification q q.property ι) (links.eps q q.property) (links.mu q q.property)]
    exact CoefficientsLE.refl _

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
