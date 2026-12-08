import Certificate.WeightEnclosureNorms
import NumericalCertificates.Auxiliary
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Breakdown
noncomputable section

def amplitudeArguments (a : Fin n → ℂ) (b ε : ℝ) : Tuple Tensor [CVec n,R0,R0] :=
  .cons (fun i => a (i 0)) (.cons (fun _ => b) (.cons (fun _ => ε) .nil))

theorem amplitudeRows_eval (a : Fin n → ℂ) (b ε : ℝ) :
    (amplitudeRows n).eval (amplitudeArguments a b ε) =
      .cons (fun _ => b-Real.sqrt (cnormSq a)+ε) .nil := by
  let sq := ∑ i : Coord [n], ((a (i 0)).re^2+(a (i 0)).im^2)
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (b-Real.sqrt sq+ε)) .nil = _
  have val : sq = cnormSq a := by
    unfold sq cnormSq
    rw [sumVector]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (a i).re^2+(a i).im^2 = ‖a i‖^2
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  simp [val,Coord]

theorem amplitudeCheck_mem (n : ℕ) (args : TensorMap (P :: T) [CVec n,R0,R0]) (w : Tensor P)
    (xs : Tuple Tensor T) (a : Fin n → ℂ) (b ε : ℝ)
    (eval : args.eval (.cons w xs) = amplitudeArguments a b ε) :
    (amplitudeCheck n args).Mem w xs ↔ 0 < b-Real.sqrt (cnormSq a)+ε := by
  unfold Region.Mem amplitudeCheck
  simp only [TensorMap.pipeMaps_eval,eval,amplitudeRows_eval]
  exact ⟨fun h => h.1 (fun j => Fin.elim0 j),fun h => ⟨fun _ => h,trivial⟩⟩

def sumArguments (a : Fin n → ℝ) (b ε : ℝ) : Tuple Tensor [Vec n,R0,R0] :=
  .cons (fun i => a (i 0)) (.cons (fun _ => b) (.cons (fun _ => ε) .nil))

theorem sumRows_eval (a : Fin n → ℝ) (b ε : ℝ) :
    (sumRows n).eval (sumArguments a b ε) =
      .cons (fun _ => b-(∑ i, a i)+ε) .nil := by
  let total := ∑ i : Coord [n], a (i 0)
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (b-total+ε)) .nil = _
  have val : total = ∑ i, a i := by unfold total; rw [sumVector]; rfl
  simp [val,Coord]

theorem sumCheck_mem (n : ℕ) (args : TensorMap (P :: T) [Vec n,R0,R0]) (w : Tensor P)
    (xs : Tuple Tensor T) (a : Fin n → ℝ) (b ε : ℝ)
    (eval : args.eval (.cons w xs) = sumArguments a b ε) :
    (sumCheck n args).Mem w xs ↔ 0 < b-(∑ i, a i)+ε := by
  unfold Region.Mem sumCheck
  simp only [TensorMap.pipeMaps_eval,eval,sumRows_eval]
  exact ⟨fun h => h.1 (fun j => Fin.elim0 j),fun h => ⟨fun _ => h,trivial⟩⟩

end
end AlpogeBuckmaster.Translation.WeightEnclosure
