import Auxiliary.ScalarFields
import Auxiliary.ShiftMesh

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode
noncomputable section

def scalarData (s : Layout) (w : Tensor (Data s)) : Tensor ScalarWitness :=
  (slice (.here : Slot [Data s] _) 0).eval (.cons w .nil)

theorem scalarData_value (s : Layout) (w : Tensor (Data s)) (f : ScalarField) :
    scalarValue (scalarData s w) f = packedEntry w 0 f.column := by
  apply slice_packedEntry (.here : Slot [Data s] _) (.cons w .nil) 0 _ f.index
  change 0 + 31 ≤ 31 + _ + _ + _ + _ + 1 + _ + _ + _ + _
  omega

attribute [local irreducible] Region.Mem

private theorem block_mem (s : Layout) (offset : ℕ) (c : Certificate (Vec width) [R0])
    (w : Tensor (Data s)) (x : Tuple Tensor (Tests s)) (p : Tensor (Vec width)) (ε : Tensor R0)
    (args : (blockArgs s offset width).eval (.cons w x) = .cons p (.cons ε .nil))
    (h : (block s offset c).Mem w x) : c.conclusion.Mem p (.cons ε .nil) := by
  unfold Region.Mem at h ⊢
  change allPositive c.conclusion.shapes ((TensorMap.pipeMaps _ c.conclusion.residuals).eval _) at h
  rw [TensorMap.pipeMaps_eval,args] at h
  exact h

set_option maxHeartbeats 1800000 in
def scalarWitness (s : Layout) (w : (certificate s).witness) : scalarCertificate.witness := by
  refine ⟨scalarData s w.val,?_⟩
  intro xs
  cases xs with | cons ε xs =>
  cases xs
  intro hp
  let x : Tuple Tensor (Tests s) := .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))
  have pre : (certificate s).premise.Mem w.val x := by unfold Region.Mem at hp ⊢; exact hp
  have pass := w.property x pre
  simp only [certificate, Region.inter_mem] at pass
  have h : (block s 0 scalarCertificate).Mem w.val x := pass.1
  exact block_mem s 0 scalarCertificate w.val x (scalarData s w.val) ε rfl h

theorem scalar_fixed (s : Layout) (w : (certificate s).witness) (f : ScalarField) (num den : ℕ)
    (hf : (f,num,den) ∈ fixedFields) : packedEntry w.val 0 f.column = (num : ℝ)/den := by
  rw [← scalarData_value s]
  exact fixed_of_scalar_witness (scalarWitness s w) f num den hf

theorem stiffRadius_nonneg (s : Layout) (w : (certificate s).witness) :
    0 ≤ packedEntry w.val 0 ScalarField.stiffRadius.column := by
  rw [← scalarData_value s]
  exact nonnegative_of_scalar_witness (scalarWitness s w) .stiffRadius (by decide)

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
