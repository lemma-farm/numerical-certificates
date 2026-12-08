import Certificate.AdjointInclusionViews
import Translation.AdjointInclusionCandidate
import Translation.OffsetEnclosureSum
import Translation.ReductionActuatorPairing
import Translation.ReductionAdjoint

namespace AlpogeBuckmaster.Translation.AdjointInclusionCandidate

open NumericalCertificates RealNode
open PotentialEntry (read)
open private column_read packed_offset from Translation.OffsetEnclosureSum
open private one from Translation.AppendBlock
open private scalarCoord from Translation.AdjointInclusionCandidate
noncomputable section

theorem pairCaps_eval (s : ReductionAdjoint.Layout n) (m : ℕ)
    (w : Tensor (ReductionActuatorPairing.Data s m)) (i j : Fin (ReductionActuatorPairing.count s)) :
    read (pairCaps s m j) w (vecCoord i) = ReductionActuatorPairing.cap s m w i j := by
  let k := ReductionActuatorPairing.count s
  let b := ReductionActuatorPairing.packedBlock s m w
  let a := ReductionActuatorPairing.offset s m i j
  let q := (((j.val*k : ℕ) : ℤ) + (i.val : ℤ)) * ((2+m : ℕ) : ℤ)
  have address : q = (a : ℤ) := by simp [q, a, k, ReductionActuatorPairing.offset]
  rw [PotentialEntry.read, pairCaps, TensorMap.pipeMaps_eval, one ((AppendBlock.suffixMap _ _).eval _)]
  change (∑ o : Coord [ReductionActuatorPairing.blockWidth s m],
    (((if ((o 0).val : ℤ) - q = 0 then 1 else 0 : ℤ) : ℝ) * b o)) = _
  rw [address]
  exact column_read b a

theorem quadraticCharge_eval (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (j : Fin (ReductionActuatorPairing.count s)) :
    read (quadraticCharge s j) w scalarCoord =
      AdjointEnclosure.adjointQuad (ReductionAdjoint.enclosure s) (ReductionAdjoint.enclosureData s w) (vecCoord j) := by
  let z := ReductionAdjoint.enclosure s
  let b := AppendBlock.blockData (ReductionAdjoint.width s) w
  let env : Tuple Tensor [AdjointEnclosure.Block z] := .cons b .nil
  rw [PotentialEntry.read, quadraticCharge, TensorMap.pipeMaps_eval, one ((AppendBlock.suffixMap _ _).eval _)]
  change (ShiftEnclosure.readAt (.here : Slot [AdjointEnclosure.Block z] _)
    (AdjointEnclosure.count z + j.val)).eval env scalarCoord = _
  have same : AdjointEnclosure.blockData z (ReductionAdjoint.enclosureData s w) = b :=
    AdjointEnclosure.pack_suffix _ _
  have fits : AdjointEnclosure.count z + AdjointEnclosure.count z ≤ AdjointEnclosure.blockWidth z := by
    unfold AdjointEnclosure.blockWidth
    omega
  have right : AdjointEnclosure.adjointQuad z (ReductionAdjoint.enclosureData s w) (vecCoord j) =
      ShiftEnclosure.packedEntry b (AdjointEnclosure.count z) j.val := by
    unfold AdjointEnclosure.adjointQuad
    rw [same]
    exact ShiftEnclosure.slice_packedEntry (.here : Slot [AdjointEnclosure.Block z] _) env _ fits j
  exact (ShiftEnclosure.readAt_eval (.here : Slot [AdjointEnclosure.Block z] _) _ env scalarCoord).trans
    ((packed_offset b (AdjointEnclosure.count z) j.val).trans right.symm)

theorem coordinate_eval {k : ℕ} (j : Fin k) (v : Tensor (Vec k)) :
    read (coordinate j) v scalarCoord = v (vecCoord j) := by
  change (ShiftEnclosure.readAt (.here : Slot [Vec k] _) j.val).eval (.cons v .nil) scalarCoord = _
  rw [ShiftEnclosure.readAt_eval]
  simp [ShiftEnclosure.packedEntry, j.isLt, Tuple.get]

end
end AlpogeBuckmaster.Translation.AdjointInclusionCandidate
