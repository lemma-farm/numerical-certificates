import Certificate.OffsetEnclosureSum
import Auxiliary.OffsetEnclosureCandidate
import Translation.Offset

namespace AlpogeBuckmaster.Translation.OffsetEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open ShiftEnclosure (packedEntry)
open private centreColumn linearColumn quadraticColumn farColumns from Certificate.OffsetEnclosureSum
open private flag from Auxiliary.ParameterDomain
open private flagAt vec_repr radius_fits scale_fits from Auxiliary.ShiftDomain
open private one from Translation.AppendBlock
noncomputable section

private theorem column_read (v : Tensor (Vec n)) (i : ℕ) :
    (∑ a : Coord [n], (((if ((a 0).val : ℤ) - (i : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) * v a)) =
      packedEntry v 0 i :=
  ShiftEnclosure.readAt_eval (.here : Slot [Vec n] _) i (.cons v .nil) scalarCoord

private theorem packed_offset (v : Tensor (Vec n)) (a b : ℕ) :
    packedEntry v 0 (a+b) = packedEntry v a b := by
  unfold packedEntry
  rw [Nat.zero_add]

private theorem centre_eval (s : Layout n) (m e : ℕ) (w : Tensor (Data s m))
    (sh : Tensor (ShiftEnclosure.Data (shiftLayout s))) (u : Coord [count s]) :
    (centreColumn s m e (.next .here)).eval (.cons sh (.cons (packedBlock s m w) .nil)) u =
      pairingValue s m w (u 0) .centre e := by
  let entry := pairingOffset m (u 0) .centre + e
  have addr : ((u 0).val : ℤ) * (coefficients (count s) : ℤ) * ((3+m : ℕ) : ℤ) + (e : ℤ) = (entry : ℤ) := by
    simp [entry, pairingOffset, Coefficient.column]
  change (∑ a : Coord [blockWidth (count s) m],
    (((if ((a 0).val : ℤ) - (((u 0).val : ℤ) * (coefficients (count s) : ℤ) *
      ((3+m : ℕ) : ℤ) + (e : ℤ)) = 0 then 1 else 0 : ℤ) : ℝ) * packedBlock s m w a)) = _
  rw [addr]
  exact (column_read (packedBlock s m w) entry).trans (packed_offset _ _ _)

private theorem linear_eval (s : Layout n) (m e : ℕ) (w : Tensor (Data s m))
    (sh : Tensor (ShiftEnclosure.Data (shiftLayout s))) (u : Coord [count s,count s]) :
    (linearColumn s m e (.next .here)).eval (.cons sh (.cons (packedBlock s m w) .nil)) u =
      pairingValue s m w (u 0) (.linear (u 1)) e := by
  let entry := pairingOffset m (u 0) (.linear (u 1)) + e
  have addr : (((u 0).val : ℤ) * (coefficients (count s) : ℤ) + (1 + ((u 1).val : ℤ))) *
      ((3+m : ℕ) : ℤ) + (e : ℤ) = (entry : ℤ) := by
    simp [entry, pairingOffset, Coefficient.column]
  change (∑ a : Coord [blockWidth (count s) m],
    (((if ((a 0).val : ℤ) - ((((u 0).val : ℤ) * (coefficients (count s) : ℤ) +
      (1 + ((u 1).val : ℤ))) * ((3+m : ℕ) : ℤ) + (e : ℤ)) = 0 then 1 else 0 : ℤ) : ℝ) *
      packedBlock s m w a)) = _
  rw [addr]
  exact (column_read (packedBlock s m w) entry).trans (packed_offset _ _ _)

private theorem quadratic_eval (s : Layout n) (m e : ℕ) (w : Tensor (Data s m))
    (sh : Tensor (ShiftEnclosure.Data (shiftLayout s))) (u : Coord [count s,count s,count s]) :
    (quadraticColumn s m e (.next .here)).eval (.cons sh (.cons (packedBlock s m w) .nil)) u =
      pairingValue s m w (u 0) (.quadratic (u 1) (u 2)) e := by
  let entry := pairingOffset m (u 0) (.quadratic (u 1) (u 2)) + e
  let source := (((u 0).val : ℤ) * (coefficients (count s) : ℤ) + (1 + (count s : ℤ) +
    ((u 1).val : ℤ) * (count s : ℤ) + ((u 2).val : ℤ))) * ((3+m : ℕ) : ℤ) + (e : ℤ)
  have addr : source = (entry : ℤ) := by
    simp [source, entry, pairingOffset, Coefficient.column]
  change (∑ a : Coord [blockWidth (count s) m],
    (((if ((a 0).val : ℤ) - source = 0 then 1 else 0 : ℤ) : ℝ) * packedBlock s m w a)) = _
  rw [addr]
  exact (column_read (packedBlock s m w) entry).trans (packed_offset _ _ _)

private theorem far_eval (s : Layout n) (m : ℕ) (w : Tensor (Data s m))
    (sh : Tensor (ShiftEnclosure.Data (shiftLayout s))) (u : Coord [count s]) :
    (farColumns s m (.next .here)).eval (.cons sh (.cons (packedBlock s m w) .nil)) u =
      tailBound s m w (u 0).val.succ := by
  let entry := tailOffset (count s) m (u 0).val.succ + 1
  let source := (pairingWidth (count s) m : ℤ) + 2 * (((u 0).val : ℤ) + 1) + 1
  have addr : source = (entry : ℤ) := by
    simp [source, entry, tailOffset]
  change (∑ a : Coord [blockWidth (count s) m],
    (((if ((a 0).val : ℤ) - source = 0 then 1 else 0 : ℤ) : ℝ) * packedBlock s m w a)) = _
  rw [addr]
  simpa only [entry, tailBound, packedEntry, Nat.zero_add] using column_read (packedBlock s m w) entry

private theorem sumInput_eval (s : Layout n) (m : ℕ) (w : Tensor (Data s m))
    (sh : Tensor (ShiftEnclosure.Data (shiftLayout s))) (d : ExtendedCertificateData (count s))
    (O : OffsetExpansionEntry (count s)) :
    (sumInput s m).eval (.cons sh (.cons (packedBlock s m w) .nil)) =
      Offset.sumArguments (ShiftEnclosure.withParameters (shiftLayout s) sh d) (withPackedOffset s m w O) := by
  let t := shiftLayout s
  let k := count s
  let env : Tuple Tensor [ShiftEnclosure.Data t, Block s m] := .cons sh (.cons (packedBlock s m w) .nil)
  let flags : Tensor (Flags k) := ShiftEnclosure.adjointFlags t
  let radius := (ShiftEnclosure.slice (l := k) .here (ShiftEnclosure.offRadius t)).eval env
  let scale := (ShiftEnclosure.slice (l := k) .here (ShiftEnclosure.offScale t)).eval env
  let stiff := (ShiftEnclosure.readAt .here ScalarField.stiffRadius.column).eval env
  let centre (e : ℕ) := (centreColumn s m e (.next .here)).eval env
  let linear (e : ℕ) := (linearColumn s m e (.next .here)).eval env
  let quadratic (e : ℕ) := (quadraticColumn s m e (.next .here)).eval env
  let farDefect := (ShiftEnclosure.readAt (.next .here) (tailOffset k m 0 + 1)).eval env
  let farAdjoint := (farColumns s m (.next .here)).eval env
  have hr (u : Coord [k]) : radius u = packedEntry sh (ShiftEnclosure.offRadius t) (u 0).val := by
    rw [← vec_repr radius u]
    exact ShiftEnclosure.slice_packedEntry .here env _ (radius_fits t) (u 0)
  have hs (u : Coord [k]) : scale u = packedEntry sh (ShiftEnclosure.offScale t) (u 0).val := by
    rw [← vec_repr scale u]
    exact ShiftEnclosure.slice_packedEntry .here env _ (scale_fits t) (u 0)
  have hf : flags = fun u => flag (ShiftEnclosure.adjoints t) (u 0) := funext fun u => by
    have h : vecCoord (u 0) = u := funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [← h]
    exact flagAt t (u 0)
  have hb : stiff = fun _ => packedEntry sh 0 ScalarField.stiffRadius.column :=
    funext (ShiftEnclosure.readAt_eval .here _ env)
  have hd : farDefect = fun _ => tailBound s m w 0 :=
    funext (ShiftEnclosure.readAt_eval (.next .here) _ env)
  have hc (e : ℕ) : centre e = fun u => pairingValue s m w (u 0) .centre e := funext (centre_eval s m e w sh)
  have hl (e : ℕ) : linear e = fun u => pairingValue s m w (u 0) (.linear (u 1)) e := funext (linear_eval s m e w sh)
  have hq (e : ℕ) : quadratic e = fun u => pairingValue s m w (u 0) (.quadratic (u 1) (u 2)) e :=
    funext (quadratic_eval s m e w sh)
  have ha : farAdjoint = fun u => tailBound s m w (u 0).val.succ := funext (far_eval s m w sh)
  change Tuple.cons flags (.cons radius (.cons scale (.cons stiff
    (.cons (centre 0) (.cons (centre 1) (.cons (linear 0) (.cons (linear 1)
    (.cons (quadratic 0) (.cons (quadratic 1) (.cons farDefect (.cons farAdjoint .nil))))))))))) = _
  rw [hf, funext hr, funext hs, hb, hd, hc 0, hc 1, hl 0, hl 1, hq 0, hq 1, ha]
  rfl

attribute [local irreducible] Offset.sum Offset.sumArguments

/-- The computed offset charge uses the same packed proposals and errors as the
pairing and exterior tests, and the same radii as the reduction. -/
theorem offsetCharges_eval (s : Layout n) (m : ℕ) (w : Tensor (Data s m))
    (d : ExtendedCertificateData (count s)) (O : OffsetExpansionEntry (count s)) (j : Fin (count s)) :
    ((offsetCharges s m).eval (.cons w .nil)).get .here (vecCoord j) =
      (Offset.withOffsetData (ShiftEnclosure.withParameters (shiftLayout s)
        (PotentialEntry.read (shiftInput s) (baseData s m w)) d) (withPackedOffset s m w O)).adjointOffset j := by
  simp only [offsetCharges, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  rw [one ((AppendBlock.prefixMap (baseWidth s) (blockWidth (count s) m)).eval _),
    one ((AppendBlock.suffixMap (baseWidth s) (blockWidth (count s) m)).eval _),
    one ((shiftInput s).eval _)]
  change (((Offset.sum (count s)).eval ((sumInput s m).eval
    (.cons (PotentialEntry.read (shiftInput s) (baseData s m w)) (.cons (packedBlock s m w) .nil)))).get .here)
      (vecCoord j) = _
  rw [sumInput_eval s m w _ d O]
  rfl

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
