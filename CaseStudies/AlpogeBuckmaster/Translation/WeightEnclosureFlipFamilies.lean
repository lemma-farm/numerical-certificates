import Certificate.WeightEnclosureFlipFamilies
import Translation.WeightEnclosureFlipTables

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates ComplexNode Breakdown Breakdown.CertCell Breakdown.CertCell.ScalarShape
open private fold_pass from Translation.WeightEnclosure
noncomputable section

private theorem reflected_pair (b : BoundLayout width e m) (idx : FlipIndex b)
    (w : (flipCertificate b idx).witness) (a c : ChartBoundLayout width) (mem : (a,c) ∈ flipPairs b idx) :
    decodeChartBound a w.val = reflectedBound (decodeChartBound c w.val) := by
  apply chartBoundFlip_eq
  intro ε he
  have pre : (flipCertificate b idx).premise.Mem w.val (slack ε) := ⟨fun _ => he,trivial⟩
  exact fold_pass _ _ _ _ (w.property _ pre) _ (List.mem_map.mpr ⟨(a,c),mem,rfl⟩)

private theorem decodeAmplitude_flip (b : BoundLayout width e m) (idx : FlipIndex b)
    (w : (flipCertificate b idx).witness) (col : HarmonicLayout width → ChartBoundLayout width)
    (hc : col ∈ amplitudeColumns width) (β : Label) :
    decodeAmplitude b w.val col (flipLabel β) = reflectedBound (decodeAmplitude b w.val col β) := by
  let lookup (β : Label) := b.harmonics.find? (fun h => h.label == β)
  have locate {β : Label} {h : HarmonicLayout width} (found : lookup β = some h) :
      ∃ j, b.harmonics.get j = h ∧ lookup (flipLabel β) = some (b.harmonics.get (idx.opposite j)) := by
    have label : h.label = β := beq_iff_eq.mp (List.find?_some (p := fun a : HarmonicLayout width => a.label == β) found)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp (List.mem_of_find?_eq_some found)
    refine ⟨j,hj,?_⟩
    have eq := idx.located j
    rw [hj,label] at eq
    exact eq
  cases found : lookup β with
  | none =>
    have other : lookup (flipLabel β) = none := by
      cases ho : lookup (flipLabel β) with
      | none => rfl
      | some h =>
        obtain ⟨j,_,none⟩ := locate ho
        simp only [flipLabel,neg_neg,Prod.mk.eta] at none
        rw [found] at none
        contradiction
    simp only [lookup] at found other
    simp only [decodeAmplitude,found,other,Option.map_none,Option.getD_none]
    rfl
  | some h =>
    obtain ⟨j,hj,other⟩ := locate found
    have pair : (col (b.harmonics.get (idx.opposite j)), col (b.harmonics.get j)) ∈ flipPairs b idx := by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_map.mpr ⟨col,hc,rfl⟩⟩
    have eq := reflected_pair b idx w _ _ pair
    rw [hj] at eq
    simp only [lookup] at found other
    simpa only [decodeAmplitude,found,other,Option.map_some,Option.getD_some] using eq

/-- Every spatial and label symmetry in the continuum hypothesis follows
from a finite family of raw table comparisons on these decoded weights. -/
theorem valuesFlip_of_witness (s : Layout width c e m) (b : BoundLayout width e m) (idx : FlipIndex b)
    (w : (flipCertificate b idx).witness) (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ) (q : Fin k → ℝ) :
    let d := withWeightBounds s b w.val D ef mf
    InstanceSplit.ValuesFlipClauses (d.pieces q) (d.bounds q) := by
  intro d
  apply valuesFlip_of_tables (decodeBoundValues b w.val (decodeWeights s w.val).chart)
  · intro β
    exact ⟨decodeAmplitude_flip b idx w _ (by simp [amplitudeColumns]) β,
      decodeAmplitude_flip b idx w _ (by simp [amplitudeColumns]) β,
      decodeAmplitude_flip b idx w _ (by simp [amplitudeColumns]) β,
      decodeAmplitude_flip b idx w _ (by simp [amplitudeColumns]) β⟩
  · exact reflected_pair b idx w _ _ (by simp [flipPairs])
  · exact reflected_pair b idx w _ _ (by simp [flipPairs])
  · exact fun i => chartBound_axisymmetric _ _
  · exact fun i => chartBound_axisymmetric _ _

/-- The two speed families use the same flipped-index tests as the harmonic
bounds. These are exactly the speed identities required by IsWeightInstance. -/
theorem speed_flip_of_witness (b : BoundLayout width e m) (idx : FlipIndex b)
    (w : (flipCertificate b idx).witness) (P : Breakdown.CellCert.GivenFields.ChartParams) :
    (∀ j y, (decodeChartBound (b.epsSpeed (idx.epsMirror j)) w.val).eval P (flipPoint y) =
      (decodeChartBound (b.epsSpeed j) w.val).eval P y) ∧
    (∀ j y, (decodeChartBound (b.muSpeed (idx.muMirror j)) w.val).eval P (flipPoint y) =
      (decodeChartBound (b.muSpeed j) w.val).eval P y) := by
  constructor
  · intro j y
    have mem : (b.epsSpeed (idx.epsMirror j),b.epsSpeed j) ∈ flipPairs b idx :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)))
    rw [reflected_pair b idx w _ _ mem,reflectedBound_flipPoint]
  · intro j y
    have mem : (b.muSpeed (idx.muMirror j),b.muSpeed j) ∈ flipPairs b idx :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)))
    rw [reflected_pair b idx w _ _ mem,reflectedBound_flipPoint]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
