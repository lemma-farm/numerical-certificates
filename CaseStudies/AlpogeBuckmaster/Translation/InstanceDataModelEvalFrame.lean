import Certificate.InstanceDataModelEval
import Translation.FarFieldVort
import Translation.ProfileAngle

namespace AlpogeBuckmaster.Translation.InstanceModel
open NumericalCertificates RealNode CellPolynomials Breakdown Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis (radialUnit angularUnit axialUnit)
open private rotateVec rotateMat from Certificate.InstanceDataModelEval
open private frameMap_coord from Translation.FarFieldVort
open private cis_eq from Translation.ProfileAngle
noncomputable section

def flat3 (a b : Fin 3) : Fin 9 := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9) (a,b)

theorem flat3_val (a b : Fin 3) : (flat3 a b).val = 3*a.val+b.val := by
  change b.val+3*a.val = 3*a.val+b.val
  exact Nat.add_comm _ _

private def delta (i j : ℤ) : ℝ := ((if i-j=0 then 1 else 0 : ℤ) : ℝ)

private def entry (u : ℂ) (i j : ℤ) : ℝ :=
  delta i 0*(delta j 0*u.re-delta j 1*u.im) +
  delta i 1*(delta j 0*u.im+delta j 1*u.re) + delta i 2*delta j 2

private theorem entry_frame (θ : ℝ) (i j : Fin 3) :
    entry (Complex.exp ((θ : ℂ)*Complex.I)) i.val j.val = frameUnit θ j i := by
  have exp : Complex.exp ((θ : ℂ)*Complex.I) = ⟨Real.cos θ,Real.sin θ⟩ := (cis_eq θ).symm
  rw [exp]
  fin_cases i <;> fin_cases j <;>
    norm_num [entry, delta, frameUnit, radialUnit, angularUnit, axialUnit, PiLp.add_apply]

theorem rotateVec_eval (v : Tensor (Vec 3)) (θ : ℝ) (i : Fin 3) :
    ((rotateVec.eval (.cons v (.cons (fun _ => Complex.exp ((θ : ℂ)*Complex.I)) .nil))).get .here
      (vecCoord i)) = ∑ a, v (vecCoord a)*frameUnit θ a i := by
  let u := Complex.exp ((θ : ℂ)*Complex.I)
  change (∑ j : Coord [3], ∑ _ : Coord [], v j * entry u i.val (j 0).val) = _
  have once (z : ℝ) : (∑ _ : Coord [], z) = z := by simp [Coord]
  simp only [once,sumVector]
  change (∑ j : Fin 3, v (vecCoord j)*entry u i.val j.val) = _
  simp only [u,entry_frame]

theorem rotateMat_eval (v : Tensor (Vec 9)) (θ : ℝ) (i j : Fin 3) :
    ((rotateMat.eval (.cons v (.cons (fun _ => Complex.exp ((θ : ℂ)*Complex.I)) .nil))).get .here
      (pairCoord i j)) =
      ∑ a : Fin 3, ∑ b : Fin 3, v (vecCoord (flat3 a b))*frameUnit θ a i*frameUnit θ b j := by
  let u := Complex.exp ((θ : ℂ)*Complex.I)
  change (∑ k : Coord [9], ∑ _ : Coord [],
    v k * entry u i.val ((k 0).val/3) * entry u j.val ((k 0).val%3)) = _
  have once (z : ℝ) : (∑ _ : Coord [], z) = z := by simp [Coord]
  simp only [once,sumVector]
  change (∑ k : Fin 9, v (vecCoord k) * entry u i.val ((k.val : ℤ)/3) * entry u j.val ((k.val : ℤ)%3)) = _
  rw [← (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have fa : (((flat3 a b).val : ℤ)/3) = a.val := by
    rw [flat3_val]
    have hh := b.isLt
    push_cast
    omega
  have fb : (((flat3 a b).val : ℤ)%3) = b.val := by
    rw [flat3_val]
    have hh := b.isLt
    push_cast
    omega
  change v (vecCoord (flat3 a b))*entry u i.val (((flat3 a b).val : ℤ)/3)*
    entry u j.val (((flat3 a b).val : ℤ)%3) = _
  rw [fa,fb]
  simp only [u,entry_frame]

theorem frameMap_entry (θ : ℝ) (v : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    CellMatField.frameMap θ v (unitVector j) i =
      ∑ a : Fin 3, ∑ b : Fin 3, v a b*frameUnit θ a i*frameUnit θ b j := by
  rw [frameMap_coord]
  have only (b : Fin 3) : (∑ k, frameUnit θ b k*unitVector j k) = frameUnit θ b j := by
    simp [unitVector,PiLp.single_apply,mul_ite]
  simp only [only, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end
end AlpogeBuckmaster.Translation.InstanceModel
