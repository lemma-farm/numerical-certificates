import Batteries.Tactic.OpenPrivate
import Auxiliary.AffineFamily
import Translation.FieldSymmetry
import Translation.MovedKeyPhaseParams
import Translation.RowShiftPhase

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
noncomputable section

/-- Decode the paper's affine profile from the common header and one payload
per centre or tangent. The same header supplies the phase at every parameter. -/
def decodeAffine (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (arity : fs.length = c.parameters)
    (w : Tensor (FamilyData c f fs)) : ProfileShapeEntry c.parameters :=
  let P := shapeParams (f.chart c) f.members (centreData c f fs w)
  let S := stepData (f.chart c) f.members (centreData c f fs w)
  { params := P
    step := StepPhase.decode c.stepCells c.stepDegree S
    stepEdge := StepPhase.edge c.stepCells c.stepDegree S
    rate := decodedPhaseRate (f.chart c) f.members (centreData c f fs w)
    centre := (givenJets (f.chart c) f.members (centreData c f fs w)).model
    centreOrigin := P.origin
    tangent := fun i =>
      let j := i.cast arity.symm
      (givenJets ((fs.get j).chart c) (fs.get j).members (tangentData c f fs w j)).model
    tangentOrigin := fun i =>
      let j := i.cast arity.symm
      (shapeParams ((fs.get j).chart c) (fs.get j).members (tangentData c f fs w j)).origin }

/-- The affine witness certifies the base shape, the moving step and every
origin, including the tangent whose payload ends at the family boundary. -/
theorem decodeAffine_shapes (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (arity : fs.length = c.parameters)
    (w : (affineCertificate c f fs arity).witness) :
    let P := decodeAffine c f fs arity w.val
    IsShapeParams P.params ∧ IsStepProfile P.step P.stepEdge ∧
      IsOriginProfile P.centreOrigin ∧ ∀ i, IsOriginProfile (P.tangentOrigin i) := by
  let centre := centreWitness c f fs arity w
  have params := shapeParams_valid _ _ centre
  exact ⟨params, StepPhase.isStepProfile (stepWitness _ _ centre), params.origin,
    fun i => (shapeParams_valid _ _ (tangentWitness c f fs arity w (i.cast arity.symm))).origin⟩

/-- All representative jet blocks used by the decoded affine profile satisfy
the paper's jet-data conditions. -/
theorem decodeAffine_jets (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (arity : fs.length = c.parameters)
    (w : (affineCertificate c f fs arity).witness) :
    IsGivenJetData (givenJets (f.chart c) f.members (centreData c f fs w.val)) ∧
      ∀ j : Fin fs.length,
        IsGivenJetData (givenJets ((fs.get j).chart c) (fs.get j).members (tangentData c f fs w.val j)) :=
  ⟨isGivenJetData_of_witness _ _ (centreWitness c f fs arity w),
    fun j => isGivenJetData_of_witness _ _ (tangentWitness c f fs arity w j)⟩


open ShiftEnclosure
open private FieldSpec.payload from Certificate.ProfileField

private abbrev stepWidth (c : Chart) := (StepPhase.Data c.stepCells c.stepDegree).shape.head!

private theorem header_le (c : Chart) (f : FieldSpec) :
    header c ≤ (Data (f.chart c) f.members).shape.head! := by
  change header c ≤ header c + (f.degree+2) + (f.members.map Member.width).sum
  omega

private theorem packed_header (c : Chart) (f : FieldSpec) (offset : ℕ) (w : Tensor (Vec n))
    (i : ℕ) (hi : i < header c) (hn : i < n) :
    packedEntry ((extract c f offset (.here : Slot [Vec n] _)).eval (.cons w .nil)) 0 i =
      packedEntry w 0 i := by
  have hlocal : i < common (f.chart c) + (f.members.map Member.width).sum :=
    hi.trans_le (header_le c f)
  simp only [packedEntry, Nat.zero_add, dite_eq_left hn, dite_eq_left hlocal]
  exact extract_header c f offset _ _ ⟨i,hlocal⟩ ⟨i,hn⟩ hi rfl

private theorem steps_same (c : Chart) (f g : FieldSpec) (offF offG : ℕ) (w : Tensor (Vec n))
    (hh : header c ≤ n) :
    stepData (f.chart c) f.members ((extract c f offF (.here : Slot [Vec n] _)).eval (.cons w .nil)) =
      stepData (g.chart c) g.members ((extract c g offG (.here : Slot [Vec n] _)).eval (.cons w .nil)) := by
  funext u
  let i : Fin (stepWidth c) := u 0
  have eu : u = vecCoord i := by
    funext j
    exact Fin.cases rfl (fun a => Fin.elim0 a) j
  rw [eu]
  have hi : i.val < header c := by
    change i.val < stepWidth c + 2 + c.parameters
    omega
  let j : Fin n := ⟨i.val,hi.trans_le hh⟩
  let jF : Fin ((Data (f.chart c) f.members).shape.head!) := ⟨i.val,hi.trans_le (header_le c f)⟩
  let jG : Fin ((Data (g.chart c) g.members).shape.head!) := ⟨i.val,hi.trans_le (header_le c g)⟩
  exact (stepData_entry (f.chart c) f.members _ i jF rfl).trans <|
    (extract_header c f offF _ _ jF j hi rfl).trans <|
    (extract_header c g offG _ _ jG j hi rfl).symm.trans <|
    (stepData_entry (g.chart c) g.members _ i jG rfl).symm

/-- Moving the tangent's own shape is equivalent to moving the centre shape and
installing the tangent's origin. The chart and phase read the common header. -/
theorem tangent_movedShape_eq (c : Chart) (f : FieldSpec) (fs : List FieldSpec)
    (w : Tensor (FamilyData c f fs)) (q : Tensor (Vec c.parameters)) (j : Fin fs.length) :
    let g := fs.get j
    let a := centreData c f fs w
    let b := tangentData c f fs w j
    movedShapeParams (g.chart c) g.members b q =
      withOrigin (movedShapeParams (f.chart c) f.members a q) (shapeParams (g.chart c) g.members b).origin := by
  intro g a b
  have hh : header c ≤ (FamilyData c f fs).shape.head! := by
    change header c ≤ header c + FieldSpec.payload f + (fs.map FieldSpec.payload).sum
    omega
  have entries (i : ℕ) (hi : i < header c) : packedEntry a 0 i = packedEntry b 0 i := by
    change packedEntry ((extract c f (header c) (.here : Slot [FamilyData c f fs] _)).eval (.cons w .nil)) 0 i =
      packedEntry ((extract c g (tangentOffset c f fs j.val) (.here : Slot [FamilyData c f fs] _)).eval
        (.cons w .nil)) 0 i
    rw [packed_header c f (header c) w i hi (hi.trans_le hh),
      packed_header c g (tangentOffset c f fs j.val) w i hi (hi.trans_le hh)]
  have step : stepData (f.chart c) f.members a = stepData (g.chart c) g.members b :=
    steps_same c f g (header c) (tangentOffset c f fs j.val) w hh
  have phase : decodedBasePhase (f.chart c) f.members a = decodedBasePhase (g.chart c) g.members b := by
    unfold decodedBasePhase
    change logPhase (packedEntry a 0 (stepWidth c)) (packedEntry a 0 (stepWidth c+1)) =
      logPhase (packedEntry b 0 (stepWidth c)) (packedEntry b 0 (stepWidth c+1))
    have hwidth : header c = stepWidth c+2+c.parameters := rfl
    rw [entries (stepWidth c) (by omega), entries (stepWidth c+1) (by omega)]
  have rate : decodedPhaseRate (f.chart c) f.members a = decodedPhaseRate (g.chart c) g.members b := by
    funext i
    change packedEntry a (stepWidth c+2) i.val = packedEntry b (stepWidth c+2) i.val
    have hwidth : header c = stepWidth c+2+c.parameters := rfl
    have hi : i.val < c.parameters := i.isLt
    simpa only [packedEntry, Nat.zero_add] using entries (stepWidth c+2+i.val) (by omega)
  simp only [movedShapeParams, movedParams, withOrigin, shapeParams, step, phase, rate]
  rfl

end
end AlpogeBuckmaster.Translation.ProfileField

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation ProfileField
noncomputable section

/-- The shape entry of the profile block packed into the shift witness. -/
def decodeProfile (s : Layout) (w : Tensor (Data s)) : ProfileShapeEntry s.chart.parameters :=
  decodeAffine s.chart s.centre s.tangents s.arity (familyData s w)

theorem decodeProfile_shapes (s : Layout) (w : (certificate s).witness) :
    let P := decodeProfile s w.val
    IsShapeParams P.params ∧ IsStepProfile P.step P.stepEdge ∧
      IsOriginProfile P.centreOrigin ∧ ∀ i, IsOriginProfile (P.tangentOrigin i) :=
  decodeAffine_shapes s.chart s.centre s.tangents s.arity (familyWitness s w)

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
