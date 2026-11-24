import Translation.AssemblyRowFunctionalNativeBand
import Translation.AssemblyRowBand

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeBand

open NumericalCertificates
open TreeCandidate.Program (read read_pairKernel read_pipeMaps)
open AssemblyElimination (Coeff ofCoeff BandFields)
open Breakdown (alternatingSymbol)
open private collect product conjugate from Translation.AssemblyRowCrossCoefficients

noncomputable section

private theorem conjugate_right_product (a b : Coeff d) (i j : Fin (d+d+1)) :
    starRingEnd ℂ (product a (conjugate b) i j) = product (conjugate a) b i j := by
  simp only [product, collect, map_sum, apply_ite, map_mul, map_zero, conjugate, Complex.conj_conj]

private theorem product_comm_same (a b : Coeff d) (i j : Fin (d+d+1)) :
    product a b i j = product b a i j := by
  let I := Fin (d+1) × Fin (d+1)
  unfold product collect
  rw [← (Equiv.prodComm I I).sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.prodComm_apply, Prod.swap, Nat.add_comm, mul_comm]

private theorem conjugate_left_product (a b : Coeff d) (i j : Fin (d+d+1)) :
    starRingEnd ℂ (product (conjugate a) b i j) = product (conjugate b) a i j := by
  rw [product_comm_same (conjugate a) b, conjugate_right_product]

private theorem strain_formula (velocity tests : Fin 3 → Coeff d) (a b : Fin 3)
    (p q : Fin (d+d+1)) :
    conjugate (∑ i : Fin 3, (alternatingSymbol i b a : ℂ) •
      ∑ s : Fin 3, ∑ l : Fin 3, (alternatingSymbol i s l : ℂ) •
        product (velocity s) (conjugate (tests l))) p q =
    product (conjugate (velocity b)) (tests a) p q -
      product (conjugate (velocity a)) (tests b) p q := by
  change starRingEnd ℂ ((∑ i : Fin 3, (alternatingSymbol i b a : ℂ) •
    ∑ s : Fin 3, ∑ l : Fin 3, (alternatingSymbol i s l : ℂ) •
      product (velocity s) (conjugate (tests l))) p q) = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    Complex.conj_ofReal, conjugate_right_product]
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_three, alternatingSymbol] <;> ring

private theorem velocity_formula (vorticity tests : Fin 3 → Coeff d) (a : Fin 3)
    (p q : Fin (d+d+1)) :
    conjugate (∑ s : Fin 3, ∑ l : Fin 3, (alternatingSymbol a s l : ℂ) •
      product (conjugate (tests s)) (vorticity l)) p q =
    product (conjugate (vorticity (cycleLast a))) (tests (cycleNext a)) p q -
      product (conjugate (vorticity (cycleNext a))) (tests (cycleLast a)) p q := by
  change starRingEnd ℂ ((∑ s : Fin 3, ∑ l : Fin 3, (alternatingSymbol a s l : ℂ) •
    product (conjugate (tests s)) (vorticity l)) p q) = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    Complex.conj_ofReal, conjugate_left_product]
  fin_cases a <;> norm_num [Fin.sum_univ_three, alternatingSymbol, cycleNext, cycleLast] <;> ring

theorem crossTerm_read (j : Fin 12) (velocity vorticity tests : Fin 3 → Coefficients P d)
    (w : Tensor P) :
    tableCoeff (read (crossTerm j velocity vorticity tests) w) =
      crossCoefficients (fun a => tableCoeff (read (velocity a) w))
        (fun a => tableCoeff (read (vorticity a) w)) (fun a => tableCoeff (read (tests a) w)) j := by
  let V := fun a => tableCoeff (read (velocity a) w)
  let O := fun a => tableCoeff (read (vorticity a) w)
  let F := fun a => tableCoeff (read (tests a) w)
  funext p q
  change read (crossTerm j velocity vorticity tests) w (pairCoord p q) =
    crossCoefficients V O F j p q
  by_cases h : j.val < 9
  · rw [crossTerm, dite_eq_left h, strainTerm, signedTerm_read, crossCoefficients, dite_eq_left h]
    exact (strain_formula V F _ _ p q).symm
  · rw [crossTerm, dite_eq_right h, velocityTerm, signedTerm_read, crossCoefficients, dite_eq_right h]
    exact (velocity_formula O F _ p q).symm

theorem bandResidual_read (j : Fin 12) (stored : Coefficients P b)
    (velocity vorticity tests : Fin 3 → Coefficients P d) (w : Tensor P) :
    read (bandResidual j stored velocity vorticity tests) w = fun o =>
      crossPad (ofCoeff (tableCoeff (read stored w))) (le_max_left b (d+d)) (o 0) (o 1) -
      crossPad (ofCoeff (crossCoefficients (fun a => tableCoeff (read (velocity a) w))
        (fun a => tableCoeff (read (vorticity a) w))
        (fun a => tableCoeff (read (tests a) w)) j)) (le_max_right b (d+d)) (o 0) (o 1) := by
  let out := max b (d+d)
  let lhs := crossPad (ofCoeff (tableCoeff (read stored w))) (le_max_left b (d+d))
  let rhs := crossPad (ofCoeff (crossCoefficients (fun a => tableCoeff (read (velocity a) w))
    (fun a => tableCoeff (read (vorticity a) w)) (fun a => tableCoeff (read (tests a) w)) j))
    (le_max_right b (d+d))
  have entry (i j' : Fin (out+1)) :
      read (bandResidual j stored velocity vorticity tests) w (pairCoord i j') =
        lhs i j' - rhs i j' := by
    unfold bandResidual
    rw [read_pairKernel, subtract_eval]
    simp only [read_pipeMaps]
    change ((extendCoefficients b out).eval (.cons (read stored w) .nil)).get .here
      (pairCoord i j') -
      ((extendCoefficients (d+d) out).eval (.cons (read (crossTerm j velocity vorticity tests) w) .nil)).get
        .here (pairCoord i j') = _
    rw [extend_eval (le_max_left b (d+d)), extend_eval (le_max_right b (d+d)), crossTerm_read]
  funext (o : Coord [out+1,out+1])
  have eta : pairCoord (o 0) (o 1) = o := by
    funext a
    exact Fin.cases rfl (fun b => Fin.cases rfl (fun c => c.elim0) b) a
  exact eta ▸ entry (o 0) (o 1)

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeBand
