import Translation.PotentialSeriesScalar

namespace AlpogeBuckmaster.Translation.PotentialSeries
open NumericalCertificates Breakdown.PotentialShape
open Breakdown.CertCell.GivenShape (FieldKey IsJetAxis)
noncomputable section

private def paperKey (k : Key) : FieldKey := ⟨k.1, k.2⟩

private def packedKey (k : FieldKey) : Key := (k.label, k.phaseIndex)

private def component : PotComponent → Component
  | .plus => .plus
  | .minus => .minus
  | .axial => .axial

/-- Read all thirteen scalar jets at each stored key without changing its label. -/
def decode (s : Layout P) (w : Tensor P) : Breakdown.PotentialShape.PotentialSeries where
  keys := (s.keys.map paperKey).toFinset
  data κ :=
    let K := s.data (packedKey κ)
    ⟨fun c => (K.theta (component c)).decode w,
     fun c => (K.phi (component c)).decode w,
     fun c => (K.radialFlux (component c)).decode w,
     fun c => (K.polarFlux (component c)).decode w,
     K.pressure.decode w⟩

private theorem key_mem (s : Layout P) (w : Tensor P) (κ : FieldKey) (hκ : κ ∈ (decode s w).keys) :
    packedKey κ ∈ s.keys := by
  change κ ∈ (s.keys.map paperKey).toFinset at hκ
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hκ)
  exact hq

private theorem mesh_of_axis {a : Breakdown.CertCell.GivenShape.JetAxis} {lo hi : ℝ}
    (h : IsJetAxis a lo hi) : IsJetMesh a lo hi :=
  ⟨h.sorted, h.first, h.last⟩

/-- All scalar, axis and endpoint conditions come from the packed jet checks
and the depth and weight orders in the same layout. -/
theorem valid (s : Layout P) (w : (certificate s).witness) :
    IsPotentialSeries (decode s w.val) := by
  have check (κ : FieldKey) (hκ : κ ∈ (decode s w.val).keys) (k : Kind) (c : Component) :
      ScalarPass ((s.data (packedKey κ)).scalar k c) w.val k (packedKey κ).nonAxis :=
    scalar_pass s w (packedKey κ) (key_mem s w.val κ hκ) k c
  have axis (κ : FieldKey) (hn : κ.label.1 ≠ 0) : (packedKey κ).nonAxis = true := decide_eq_true hn
  have onAxis (κ : FieldKey) (he : κ.label.1 = 0) : (packedKey κ).nonAxis = false :=
    decide_eq_false (fun hn => hn he)
  constructor
  · intro κ hκ c
    have h := check κ hκ .theta (component c)
    exact ⟨class_of_pass h, start_of_pass h, end_of_pass h⟩
  · intro κ hκ c
    have h := check κ hκ .phi (component c)
    exact ⟨class_of_pass h, start_of_pass h, end_of_pass h⟩
  · intro κ hκ hn c
    have h := check κ hκ .theta (component c)
    rw [axis κ hn] at h
    exact axis_of_pass h (Or.inl rfl)
  · intro κ hκ hn c
    have h := check κ hκ .phi (component c)
    rw [axis κ hn] at h
    exact axis_of_pass h (Or.inr rfl)
  · intro κ hκ c
    obtain ⟨ht,hx⟩ := axes_of_pass (check κ hκ .radialFlux (component c))
    exact ⟨ht, mesh_of_axis hx⟩
  · intro κ hκ c
    obtain ⟨ht,hx⟩ := axes_of_pass (check κ hκ .polarFlux (component c))
    exact ⟨mesh_of_axis ht, hx⟩
  · intro κ hκ c
    exact ⟨end_of_pass (check κ hκ .radialFlux (component c)),
      end_of_pass (check κ hκ .polarFlux (component c))⟩
  · intro κ hκ
    exact class_of_pass (check κ hκ .pressure .axial)
  · intro κ hκ
    exact end_of_pass (check κ hκ .pressure .axial)
  · intro κ hκ hn
    have h := check κ hκ .pressure .axial
    rw [axis κ hn] at h
    exact pressure_axis_of_pass h
  · intro κ hκ he
    have h := check κ hκ .pressure .axial
    rw [onAxis κ he] at h
    exact pressure_start_of_pass h

end
end AlpogeBuckmaster.Translation.PotentialSeries
