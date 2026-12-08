import Certificate.InstanceDataModes
import Translation.FieldKeys

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
noncomputable section

theorem mem_actuatorBand (jmax : ℕ) (ι : ℤ × ℤ) :
    ι ∈ actuatorBand jmax ↔ |ι.2| ≤ jmax ∧ |ι.2-ι.1| ≤ jmax := by
  constructor
  · intro h
    obtain ⟨⟨b,d⟩, hp, rfl⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    exact ⟨abs_le.mpr hp.1, abs_le.mpr (by simpa using hp.2)⟩
  · intro h
    refine Finset.mem_image.mpr ⟨(ι.2, ι.2-ι.1), ?_, ?_⟩
    · rw [Finset.mem_product]
      exact ⟨Finset.mem_Icc.mpr (abs_le.mp h.1), Finset.mem_Icc.mpr (abs_le.mp h.2)⟩
    · exact Prod.ext (by simp) rfl

theorem fieldModes_eq (c : ProfileField.Chart) (members : List ProfileField.Member)
    (w : Tensor (ProfileField.Data c members)) :
    labelsOf (ProfileField.givenJets c members w).model = fieldModes members := by
  simp only [labelsOf, GivenJetData.model, closureData, ProfileField.givenJets_keys, fieldModes]
  rfl

private theorem excludedHarmonics_mem (m jmax : ℕ) {ι : ℤ × ℤ}
    (h : ι ∈ actuatorBand jmax) :
    labelHarmonic m ι ∈ excludedHarmonics m jmax ∧
      -labelHarmonic m ι ∈ excludedHarmonics m jmax := by
  have hi := Finset.mem_image.mpr ⟨ι, h, (rfl : labelHarmonic m ι = _)⟩
  exact ⟨Finset.mem_union_left _ hi, Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨labelHarmonic m ι, hi, rfl⟩)⟩

theorem modeValid_of_witness (s : ModeLayout k nE nM) (w : (modeCertificate P s).witness) :
    s.Valid := by
  let xs : Tuple Tensor [R0] := .cons (fun _ => 1) .nil
  have premise : (modeCertificate P s).premise.Mem w.val xs :=
    ⟨fun _ => zero_lt_one,trivial⟩
  have passed := (w.property xs premise).1 (fun u => Fin.elim0 u)
  let test : Step [P,R0] R0 := ∑ᵀ over [] => if s.Valid then 1 else 0
  change 0 < test.eval (.cons w.val xs) (fun u => Fin.elim0 u) at passed
  by_contra bad
  simp only [test, ite_eq_right bad] at passed
  exact (lt_irrefl (0 : ℝ)) passed

/-- The finite rectangle and signed harmonic exclusions give exactly the
actuator restrictions for every query using the decoded piece modes. -/
theorem isActuatorInstance (s : ModeLayout k nE nM) (h : s.Valid)
    (D : CellLayerData k C nE nM)
    (azimuth : D.azimuthOrder = s.azimuth)
    (eps : ∀ q ∈ D.cert.params, ∀ β, ((D.pieces q).epsP β).modes = ↑(s.eps β))
    (mu : ∀ q ∈ D.cert.params, ∀ β, ((D.pieces q).muP β).modes = ↑(s.mu β)) :
    Instance.IsActuatorInstance D s.actuators s.actuatorRange := by
  refine ⟨azimuth ▸ h.1, fun i ι hi => (mem_actuatorBand _ _).1 (h.2.1 i hi), ?_, ?_⟩
  · intro q hq β ι ha hb
    rw [eps q hq β, azimuth, PieceWeights.inPiece]
    obtain ⟨pos, neg⟩ := excludedHarmonics_mem s.azimuth s.actuatorRange ((mem_actuatorBand _ _).2 ⟨ha,hb⟩)
    intro hm
    exact hm.elim (fun hp => Finset.disjoint_left.mp (h.2.2.1 β) hp pos)
      (fun hn => Finset.disjoint_left.mp (h.2.2.1 β) hn neg)
  · intro q hq β ι ha hb
    rw [mu q hq β, azimuth, PieceWeights.inPiece]
    obtain ⟨pos, neg⟩ := excludedHarmonics_mem s.azimuth s.actuatorRange ((mem_actuatorBand _ _).2 ⟨ha,hb⟩)
    intro hm
    exact hm.elim (fun hp => Finset.disjoint_left.mp (h.2.2.2 β) hp pos)
      (fun hn => Finset.disjoint_left.mp (h.2.2.2 β) hn neg)

end
end AlpogeBuckmaster.Translation.InstanceData
