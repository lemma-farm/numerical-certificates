import Batteries.Tactic.OpenPrivate
import Auxiliary.StiffNorm
import Auxiliary.ParameterDomain

namespace AlpogeBuckmaster.Translation.Parameters
open NumericalCertificates RealNode
open private gate gate_eq from Auxiliary.StiffNorm
open private flag from Auxiliary.ParameterDomain
noncomputable section

def stiffOffsetArguments (a : Tensor (Flags k)) (F : Tensor (Mat k k))
    (m s q : Fin k → ℝ) (b ε : ℝ) :
    Tuple Tensor [Flags k, Mat k k, Vec k, Vec k, Vec k, R0, R0] :=
  .cons a (.cons F (.cons (fun u => m (u 0)) (.cons (fun u => s (u 0))
    (.cons (fun u => q (u 0)) (.cons (fun _ => b) (.cons (fun _ => ε) .nil))))))

theorem adjointSet_flag (A : Finset (Fin k)) :
    adjointSet (fun u => flag A (u 0)) = A := by
  ext i
  rw [adjointSet, Finset.mem_filter]
  by_cases h : i ∈ A <;> simp [flag, vecCoord, h]

theorem stiffOffset_eval (a : Tensor (Flags k)) (F : Tensor (Mat k k))
    (m s q : Fin k → ℝ) (b ε : ℝ) (o : Coord []) :
    ((stiffOffset k).eval (stiffOffsetArguments a F m s q b ε)).get .here o =
      b - Real.sqrt (∑ j ∈ (adjointSet a)ᶜ, (∑ i, F (pairCoord i j) * m i - s j * q j)^2) + ε := by
  let image (j : Fin k) := ∑ u : Coord [k,k], ∑ v : Coord [k],
    F u * m (v 0) * gate j (u 1) * gate (u 0) (v 0)
  have image_eq (j : Fin k) : image j = ∑ i, F (pairCoord i j) * m i := by
    dsimp only [image]
    simp_rw [sumMatrix, sumVector]
    change (∑ i : Fin k, ∑ l : Fin k, ∑ h : Fin k,
      F (pairCoord i l) * m h * gate j l * gate i h) = _
    simp [gate_eq, mul_ite]
  let sq := ∑ u : Coord [k], ∑ v : Coord [k], ∑ w : Coord [k], ∑ x : Coord [k],
    ((if a u = 0 then 1 else 0 : ℤ) : ℝ) * (image (v 0) - s (w 0) * q (x 0))^2 *
      gate (u 0) (v 0) * gate (u 0) (w 0) * gate (u 0) (x 0)
  have sq_eq : sq = ∑ j ∈ (adjointSet a)ᶜ, (∑ i, F (pairCoord i j) * m i - s j * q j)^2 := by
    dsimp only [sq]
    simp_rw [sumVector]
    change (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, ∑ h : Fin k,
      ((if a (vecCoord i) = 0 then 1 else 0 : ℤ) : ℝ) * (image j - s l * q h)^2 *
        gate i j * gate i l * gate i h) = _
    simp [gate_eq, mul_ite, image_eq, adjointSet, Finset.sum_filter, ite_mul]
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (b - Real.sqrt sq + ε)) = _
  simp [Coord, sq_eq]

end
end AlpogeBuckmaster.Translation.Parameters
