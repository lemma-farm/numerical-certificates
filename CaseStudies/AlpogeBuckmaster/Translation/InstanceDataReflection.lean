import Certificate.InstanceDataReflection
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates ComplexNode Breakdown.CertCell WeightEnclosure
noncomputable section

private theorem flipLabel_twice (i : ℤ × ℤ) : flipLabel (flipLabel i) = i := by
  simp [flipLabel]

theorem classOf_eq_default_of_not_mem (s : WeightEnclosure.Layout width c nE nM) (i : ℤ × ℤ)
    (h : i ∉ classLabels s) : s.classOf i = s.defaultClass := by
  have none : s.classTable.find? (fun p => p.1 == labelRepresentative i) = none := by
    apply List.find?_eq_none.mpr
    intro a ha matchLabel
    have e : a.1 = labelRepresentative i := beq_iff_eq.mp matchLabel
    have present : labelRepresentative i ∈ (s.classTable.map Prod.fst).toFinset := by
      rw [← e, List.mem_toFinset]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    unfold labelRepresentative at present
    split at present
    · exact h (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨-i,present,neg_neg _⟩))
    · exact h (Finset.mem_union_left _ present)
  simp only [WeightEnclosure.Layout.classOf, none, Option.map_none, Option.getD_none]

/-- The tests over the explicit table and its flipped labels also cover
the default class of every remaining harmonic. -/
theorem classOf_flip (s : WeightEnclosure.Layout width c nE nM) (m : Mirrors c nE nM)
    (h : m.Valid s) (i : ℤ × ℤ) :
    s.classOf (flipLabel i) = m.classesOf (s.classOf i) := by
  by_cases hi : i ∈ reflectedLabels s
  · exact h.2.1 i hi
  · have base : i ∉ classLabels s := fun hb => hi (Finset.mem_union_left _ hb)
    have flipped : flipLabel i ∉ classLabels s := fun hb =>
      hi (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨flipLabel i,hb,flipLabel_twice i⟩))
    rw [classOf_eq_default_of_not_mem s i base, classOf_eq_default_of_not_mem s (flipLabel i) flipped, h.1]

theorem mirrorsValid_of_witness (s : WeightEnclosure.Layout width c nE nM) (m : Mirrors c nE nM)
    (w : (reflectionCertificate s m).witness) : m.Valid s := by
  let xs : Tuple Tensor [R0] := .cons (fun _ => 1) .nil
  have premise : (reflectionCertificate s m).premise.Mem w.val xs := ⟨fun _ => zero_lt_one,trivial⟩
  have pass := (w.property xs premise).1 (fun u => Fin.elim0 u)
  let test : Step [CVec width,R0] R0 := ∑ᵀ over [] => if m.Valid s then 1 else 0
  change 0 < test.eval (.cons w.val xs) (fun u => Fin.elim0 u) at pass
  by_contra bad
  simp only [test, ite_eq_right bad] at pass
  exact (lt_irrefl (0 : ℝ)) pass

end
end AlpogeBuckmaster.Translation.InstanceData
