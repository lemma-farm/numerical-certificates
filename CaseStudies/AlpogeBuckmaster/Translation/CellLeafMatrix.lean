import Certificate.CellLeafMatrix
import Translation.EnergyLeafLowSlots
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates EnergyLeaf Matrix
open Breakdown.CellCert.CellAnalysis
open ComplexNode.CoordinateEvaluation
open private sum_cons from Auxiliary.EnergyLeafLowSlots
noncomputable section

/-- Decode the same coefficient table used when forming the finite energy leaf. -/
def matrixAt (a : Tensor (LocalCoefficients dr dz)) (p : ℝ × ℝ) : Matrix (Fin 12) (Fin 12) ℂ :=
  decodeLocalCoefficients a p

theorem matrixAt_continuous (a : Tensor (LocalCoefficients dr dz)) (i j : Fin 12) :
    Continuous (fun p => matrixAt a p i j) := by
  unfold matrixAt decodeLocalCoefficients
  fun_prop

theorem matrixAt_bound (a : Tensor (LocalCoefficients dr dz)) (K : CellBox) :
    ∃ C : ℝ, ∀ p ∈ K.rect, ∀ i j, ‖matrixAt a p i j‖ ≤ C := by
  have compact : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  have bounded (i j : Fin 12) : ∃ C : ℝ, ∀ p ∈ K.rect, ‖matrixAt a p i j‖ ≤ C :=
    compact.exists_bound_of_continuousOn (matrixAt_continuous a i j).continuousOn
  choose bound entry_le using bounded
  obtain ⟨C, hC⟩ := (Set.finite_range (fun ij : Fin 12 × Fin 12 => bound ij.1 ij.2)).bddAbove
  exact ⟨C, fun p hp i j => (entry_le i j p hp).trans (hC (Set.mem_range_self (i,j)))⟩

theorem matrixAt_regular (a : Tensor (LocalCoefficients dr dz)) (K : CellBox) :
    (∀ i j, Measurable (fun p => matrixAt a p i j)) ∧
      ∃ C : ℝ, ∀ p ∈ K.rect, ∀ i j, ‖matrixAt a p i j‖ ≤ C :=
  ⟨fun i j => (matrixAt_continuous a i j).measurable, matrixAt_bound a K⟩

def matrixArgs (a : Tensor (LocalCoefficients dr dz)) (p : ℝ × ℝ) :
    Tuple Tensor [LocalCoefficients dr dz, R0, R0] :=
  .cons a (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil))

private theorem sumCoefficients {S : Type*} [AddCommMonoid S] (f : Coord [12,12,r,z] → S) :
    (∑ u, f u) = ∑ i : Fin 12, ∑ j : Fin 12, ∑ k : Fin r, ∑ l : Fin z,
      f (localCoeffCoord i j k l) := by
  rw [sum_cons]
  simp_rw [sum_cons (a := 12) (s := [r,z]), sumMatrix]
  rfl

theorem evaluate_matrixAt (a : Tensor (LocalCoefficients dr dz)) (p : ℝ × ℝ) (i j : Fin 12) :
    ((evaluate dr dz).eval (matrixArgs a p)).get .here (pairCoord i j) = matrixAt a p i j := by
  change (∑ u : Coord [12,12,dr+1,dz+1], ∑ _ : Coord [], ∑ _ : Coord [],
    a u * (p.1 : ℂ)^((u 2).val : ℤ).toNat * (p.2 : ℂ)^((u 3).val : ℤ).toNat *
      (((gate i (u 0) : ℤ) : ℝ) : ℂ) * (((gate j (u 1) : ℤ) : ℝ) : ℂ)) = _
  simp_rw [sum_scalar, Int.toNat_natCast, Complex.ofReal_intCast, sumCoefficients]
  change (∑ i' : Fin 12, ∑ j' : Fin 12, ∑ k : Fin (dr+1), ∑ l : Fin (dz+1),
    a (localCoeffCoord i' j' k l) * (p.1 : ℂ)^k.val * (p.2 : ℂ)^l.val *
      (gate i i' : ℂ) * (gate j j' : ℂ)) = _
  simp [gate_cast, mul_ite, Finset.sum_ite_irrel, matrixAt, decodeLocalCoefficients]

def hermitianArgs (a : Tensor (LocalCoefficients dr dz)) (ε : ℝ) :
    Tuple Tensor [LocalCoefficients dr dz, R0] :=
  .cons a (.cons (fun _ => ε) .nil)

private theorem sumCoefficientGate (f : Coord [12,12,r,z] → ℝ)
    (i j : Fin 12) (k : Fin r) (l : Fin z) :
    (∑ u, f u * (gate i (u 0) : ℝ) * (gate j (u 1) : ℝ) * (gate k (u 2) : ℝ) *
      (gate l (u 3) : ℝ)) = f (localCoeffCoord i j k l) := by
  rw [sumCoefficients]
  change (∑ i' : Fin 12, ∑ j' : Fin 12, ∑ k' : Fin r, ∑ l' : Fin z,
    f (localCoeffCoord i' j' k' l') * (gate i i' : ℝ) * (gate j j' : ℝ) *
      (gate k k' : ℝ) * (gate l l' : ℝ)) = _
  simp_rw [sum_gate]

theorem hermitian_eval (a : Tensor (LocalCoefficients dr dz)) (ε : ℝ)
    (i j : Fin 12) (k : Fin (dr+1)) (l : Fin (dz+1)) :
    ((hermitian dr dz).eval (hermitianArgs a ε)).get .here (localCoeffCoord i j k l) =
      ε - ‖a (localCoeffCoord i j k l) - star (a (localCoeffCoord j i k l))‖ := by
  change (∑ u : Coord [12,12,dr+1,dz+1], ∑ v : Coord [12,12,dr+1,dz+1], ∑ _ : Coord [],
    (ε - Real.sqrt (((a u - star (a v)).re)^2 + ((a u - star (a v)).im)^2)) *
      (gate i (u 0) : ℝ) * (gate j (u 1) : ℝ) * (gate k (u 2) : ℝ) * (gate l (u 3) : ℝ) *
      (gate j (v 0) : ℝ) * (gate i (v 1) : ℝ) * (gate k (v 2) : ℝ) * (gate l (v 3) : ℝ)) = _
  simp_rw [sum_scalar, sumCoefficientGate]
  simp [Complex.norm_def, Complex.normSq_apply, sq]

/-- The same finite coefficient table must pass at every positive slack. -/
def HermitianChecks (a : Tensor (LocalCoefficients dr dz)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    allPositive [[12,12,dr+1,dz+1]] ((hermitian dr dz).eval (hermitianArgs a ε))

theorem coefficients_isHermitian (a : Tensor (LocalCoefficients dr dz)) (checks : HermitianChecks a)
    (i j : Fin 12) (k : Fin (dr+1)) (l : Fin (dz+1)) :
    star (a (localCoeffCoord j i k l)) = a (localCoeffCoord i j k l) := by
  by_contra unequal
  let difference : ℂ := a (localCoeffCoord i j k l) - star (a (localCoeffCoord j i k l))
  have hε : 0 < ‖difference‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm unequal))
  have positive (out : Tuple Tensor [⟨.real, [12,12,dr+1,dz+1]⟩])
      (h : allPositive [[12,12,dr+1,dz+1]] out) :
      0 < out.get .here (localCoeffCoord i j k l) := by
    cases out with | cons margin rest =>
    exact h.1 _
  have h := positive _ (checks ‖difference‖ hε)
  rw [hermitian_eval] at h
  change 0 < ‖difference‖ - ‖difference‖ at h
  simp at h

theorem matrixAt_isHermitian (a : Tensor (LocalCoefficients dr dz)) (checks : HermitianChecks a)
    (p : ℝ × ℝ) : (matrixAt a p).IsHermitian := by
  apply Matrix.ext
  intro i j
  change (starRingEnd ℂ) (matrixAt a p j i) = matrixAt a p i j
  simp only [matrixAt, decodeLocalCoefficients, map_sum, map_mul, map_pow, Complex.conj_ofReal]
  simp_rw [show ∀ k : Fin (dr+1), ∀ l : Fin (dz+1),
    (starRingEnd ℂ) (a (localCoeffCoord j i k l)) = a (localCoeffCoord i j k l) from
      coefficients_isHermitian a checks i j]

end
end AlpogeBuckmaster.Translation.CellLeaf
