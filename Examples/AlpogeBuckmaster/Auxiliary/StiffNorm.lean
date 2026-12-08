import Certificate.Parameters
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.Parameters
open NumericalCertificates RealNode
noncomputable section

private def gate (i j : Fin k) : ℝ := ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin k) : gate i j = if i = j then 1 else 0 := by
  by_cases eq : i = j <;> simp [gate, sub_eq_zero, eq, Fin.ext_iff.symm]

def stiffArguments (a : Tensor (Flags k)) (F : Tensor (Mat k k)) (b : ℝ)
    (x : Fin k → ℝ) (ε : ℝ) : Tuple Tensor [Flags k,Mat k k,R0,Vec k,R0] :=
  .cons a (.cons F (.cons (fun _ => b) (.cons (fun u => x (u 0)) (.cons (fun _ => ε) .nil))))

def adjointSet (a : Tensor (Flags k)) := Finset.univ.filter (fun i : Fin k => a (vecCoord i) ≠ 0)

/-- The contraction acts on frame columns. Only unflagged output coordinates
enter the square, and all input coordinates enter the norm on the right. -/
theorem stiffNorm_eval (a : Tensor (Flags k)) (F : Tensor (Mat k k)) (b : ℝ)
    (x : Fin k → ℝ) (ε : ℝ) (o : Coord []) :
    ((stiffNorm k).eval (stiffArguments a F b x ε)).get .here o =
      b^2 * (∑ i, x i^2) - (∑ j ∈ (adjointSet a)ᶜ, (∑ i, F (pairCoord i j) * x i)^2) + ε := by
  let image (j : Fin k) := ∑ u : Coord [k,k], ∑ v : Coord [k],
    F u * x (v 0) * gate j (u 1) * gate (u 0) (v 0)
  have image_eq (j : Fin k) : image j = ∑ i, F (pairCoord i j) * x i := by
    dsimp only [image]
    simp_rw [sumMatrix, sumVector]
    change (∑ i : Fin k, ∑ l : Fin k, ∑ m : Fin k,
      F (pairCoord i l) * x m * gate j l * gate i m) = _
    simp [gate_eq, mul_ite]
  let sq := ∑ u : Coord [k], ∑ v : Coord [k],
    ((if a u = 0 then 1 else 0 : ℤ) : ℝ) * (image (v 0))^2 * gate (u 0) (v 0)
  have sq_eq : sq = ∑ j ∈ (adjointSet a)ᶜ, (∑ i, F (pairCoord i j) * x i)^2 := by
    dsimp only [sq]
    simp_rw [sumVector]
    change (∑ i : Fin k, ∑ j : Fin k,
      ((if a (vecCoord i) = 0 then 1 else 0 : ℤ) : ℝ) * (image j)^2 * gate i j) = _
    simp only [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, image_eq]
    simp [adjointSet, Finset.sum_filter, apply_ite, ite_mul]
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (b^2 * (∑ u : Coord [k], x (u 0)^2) - sq + ε)) = _
  have hx : (∑ u : Coord [k], x (u 0)^2) = ∑ i, x i^2 := sumVector _
  simp [Coord, sq_eq]
  exact Or.inl hx

end
end AlpogeBuckmaster.Translation.Parameters
