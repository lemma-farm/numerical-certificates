import Auxiliary.OffsetAffine
import Auxiliary.ShiftMesh
import Translation.ShapeValues

namespace AlpogeBuckmaster.Translation.ShapeValues
open NumericalCertificates RealNode ShiftEnclosure
noncomputable section

def frequencyCentre (t : Layout) (w : Tensor (Data t)) : ℝ :=
  packedEntry w 0 (shiftWidth t)

def frequencyTangent (t : Layout) (w : Tensor (Data t)) (i : Fin t.chart.parameters) : ℝ :=
  packedEntry w (shiftWidth t+1) i.val

/-- The tested period uses exactly these packed affine frequency coefficients. -/
theorem periodAt_affine (t : Layout) (w : Tensor (Data t)) (q : Fin t.chart.parameters → ℝ) :
    periodAt t w q = (frequencyCentre t w + ∑ i, q i * frequencyTangent t w i)⁻¹ := by
  let inputs : Tuple Tensor [Data t,Vec t.chart.parameters] := .cons w (.cons (fun u => q (u 0)) .nil)
  let slot : Slot [Data t,Vec t.chart.parameters] (Data t) := .here
  let c := (readAt slot (shiftWidth t)).eval inputs
  let f : Tensor (Vec t.chart.parameters) := (slice slot (shiftWidth t+1)).eval inputs
  let o : Coord [] := fun i => Fin.elim0 i
  have centre : c = fun _ => frequencyCentre t w := funext (readAt_eval slot _ inputs)
  have tangent : f = fun u => frequencyTangent t w (u 0) := by
    funext u
    have eta : vecCoord (u 0) = u := by
      funext j
      exact Fin.cases rfl (fun i => Fin.elim0 i) j
    rw [← eta]
    exact slice_packedEntry slot inputs (shiftWidth t+1) le_rfl (u 0)
  unfold periodAt frequency
  rw [TensorMap.pipeMaps_eval,TensorMap.pipeMaps_eval]
  change (((Offset.affine t.chart.parameters).eval (.cons (fun u => q (u 0)) (.cons c (.cons f
    (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))).get .here o)⁻¹ = _
  rw [centre,tangent]
  exact congrArg Inv.inv (Offset.affine_frequency q _ _ (fun _ => 0) (fun _ _ => 0) o)

end
end AlpogeBuckmaster.Translation.ShapeValues
