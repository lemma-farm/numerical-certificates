import Certificate.FieldRadius
import Translation.CompactField
import Translation.OriginShape

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode
noncomputable section

/-- The radius residual bounds the inverse chart at the edge of the same
compact field. -/
theorem radius_le (c : Chart) (rs : List CompactMember) (edge)
    (w : (compactField c rs edge).witness) (H : ℝ)
    (checks : ∀ ε : Tensor R0, (∀ o, 0 < ε o) →
      (radiusCheck c rs edge).Mem w.val (.cons ε (.cons (fun _ => H) .nil))) :
    (shapeParams c (rs.map CompactMember.rep) w.val).chartLength * w.val (vecCoord edge) /
      (1-w.val (vecCoord edge)) ≤ H := by
  let members := rs.map CompactMember.rep
  let L := (shapeParams c members w.val).chartLength
  let e := w.val (vecCoord edge)
  let o : Coord [] := fun i => Fin.elim0 i
  let read (j : ℕ) := (ShiftEnclosure.readAt (.here : Slot [Data c members] _) j).eval
    (.cons w.val .nil) o
  have stepPos : 0 < (StepPhase.Data c.stepCells c.stepDegree).shape.head! := by
    change 0 < 1+_+_
    omega
  have fieldPos : 0 < (Data c members).shape.head! := by
    change 0 < ((_+2+c.parameters)+(c.originDegree+2))+_
    omega
  have length : read 0 = L :=
    (sum_delta_vector_fin w.val ⟨0,fieldPos⟩).trans
      ((stepData_entry c members w.val ⟨0,stepPos⟩ ⟨0,fieldPos⟩ rfl).symm.trans
        (sum_delta_vector_fin (stepData c members w.val) ⟨0,stepPos⟩).symm)
  have cutoff : read edge.val = e := sum_delta_vector_fin w.val edge
  have den : 0 < 1-e := sub_pos.mpr (compactField_support c rs edge w).2.1
  apply (div_le_iff₀ den).mpr
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).mpr
  intro ε hε
  have mem := checks (fun _ => ε) (fun _ => hε)
  unfold Region.Mem at mem
  have margin := mem.1 o
  change 0 < ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (H*(1-read edge.val)-read 0*read edge.val+ε) at margin
  simpa [Coord,length,cutoff] using margin

end
end AlpogeBuckmaster.Translation.ProfileField
