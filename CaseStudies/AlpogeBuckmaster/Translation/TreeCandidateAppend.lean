import Certificate.AppendBlock
import Certificate.WeightEnclosure
import Translation.TreeCandidatePack

namespace AlpogeBuckmaster.Translation.TreeCandidate.Packed
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- The prefix continues to feed the cell programs. The tree projection
retains both components of each entry of the appended block. -/
def treeInput (baseWidth size : ℕ) : TensorMap [AppendBlock.Data baseWidth size] [CVec size] :=
  tensorMap [w] =>
    letTensor block : CVec size := WeightEnclosure.complexSlice w baseWidth;
    yieldTensors [block]

theorem treeInput_eval (baseWidth size : ℕ) (w : Tensor (AppendBlock.Data baseWidth size))
    (i : Fin size) :
    ((treeInput baseWidth size).eval (.cons w .nil)).get .here (vecCoord i) =
      w (vecCoord ⟨baseWidth + i.val, by omega⟩) := by
  let here : Fin (baseWidth + size) := ⟨baseWidth + i.val, by omega⟩
  have address : (here.val : ℤ) = (baseWidth : ℤ) + (i.val : ℤ) := by simp [here]
  change (∑ u : Coord [baseWidth + size],
    (((if ((u 0).val : ℤ) - ((baseWidth : ℤ) + (i.val : ℤ)) = 0 then 1 else 0 : ℤ) : ℝ) : ℂ) *
      w u) = w (vecCoord here)
  rw [sumVector, ← address]
  have gate (x : Fin (baseWidth + size)) :
      (((if (x.val : ℤ) - (here.val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) : ℂ) =
        if x = here then 1 else 0 := by
    by_cases h : x = here
    · subst x
      simp
    · have diff : x.val ≠ here.val := fun eq => h (Fin.ext eq)
      have diff' : (x.val : ℤ) ≠ (here.val : ℤ) := by exact_mod_cast diff
      simp [h, diff', sub_eq_zero]
  change (∑ x : Fin (baseWidth + size),
    (((if (x.val : ℤ) - (here.val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) : ℂ) * w (vecCoord x)) =
      w (vecCoord here)
  simp only [gate, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def appendedData (baseWidth : ℕ) (s : Layout R) (c : Codes s)
    (w : Tensor (AppendBlock.Data baseWidth (width s c))) : Tensor (Data s c) :=
  ((treeInput baseWidth (width s c)).eval (.cons w .nil)).get .here

theorem conditions_of_appended_checks (baseWidth : ℕ) (s : Layout R) (c : Codes s)
    (w : Tensor (AppendBlock.Data baseWidth (width s c))) (pass : Checks s c (appendedData baseWidth s c w)) :
    TreeConditionsGiven D R (entry s c (appendedData baseWidth s c w)) :=
  conditions_of_checks s c (appendedData baseWidth s c w) pass

end
end AlpogeBuckmaster.Translation.TreeCandidate.Packed
