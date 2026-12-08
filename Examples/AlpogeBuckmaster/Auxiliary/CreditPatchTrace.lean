import Certificate.CreditPatchTrace
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode
noncomputable section

private def delta (a b : ℤ) : ℝ := ((if a-b = 0 then 1 else 0 : ℤ) : ℝ)

private theorem delta_eq (a b : ℤ) : delta a b = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [delta, sub_eq_zero,h]

private theorem delta_fin (i j : Fin n) : delta i.val j.val = if i = j then 1 else 0 := by
  simp [delta_eq,Fin.ext_iff.symm]

private def shiftedTerm (B : Tensor (Mat tests degree)) (o : Coord [tests,degree+1]) : ℝ :=
  ∑ b : Coord [tests,degree], delta (o 1).val ((b 1).val+1) * B b * delta (o 0).val (b 0).val

def shiftedCoeff (B : Tensor (Mat tests degree)) (i : Fin tests) (e : Fin (degree+1)) : ℝ :=
  ∑ k : Fin degree, if e = k.succ then B (pairCoord i k) else 0

private theorem shiftedTerm_eval (B : Tensor (Mat tests degree)) (i : Fin tests) (e : Fin (degree+1)) :
    shiftedTerm B (pairCoord i e) = shiftedCoeff B i e := by
  unfold shiftedTerm shiftedCoeff
  rw [sumMatrix]
  change (∑ j : Fin tests, ∑ k : Fin degree, delta e.val ((k.val : ℤ)+1) * B (pairCoord j k) * delta i.val j.val) = _
  simp_rw [← Finset.sum_mul]
  simp only [delta_fin,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hd (k : Fin degree) : delta e.val ((k.val : ℤ)+1) = if e = k.succ then 1 else 0 := by
    simpa only [Fin.val_succ, Nat.cast_succ] using delta_fin e k.succ
  simp [hd, ite_mul]

private def expansionTerm (L : Tensor (Mat tests data)) (owner : Tensor (Flags data))
    (S : Tensor (Mat data (degree+1))) (segment : ℤ) (o : Coord [tests,degree+1]) : ℝ :=
  ∑ x : Coord [tests,data], ∑ v : Coord [data], ∑ y : Coord [data,degree+1],
    delta (owner v) segment * L x * S y * delta (o 0).val (x 0).val *
      delta (x 1).val (v 0).val * delta (x 1).val (y 0).val * delta (o 1).val (y 1).val

def expandedCoeff (L : Tensor (Mat tests data)) (owner : Tensor (Flags data))
    (S : Tensor (Mat data (degree+1))) (segment : ℤ) (i : Fin tests) (e : Fin (degree+1)) : ℝ :=
  ∑ d : Fin data, if owner (vecCoord d) = segment then L (pairCoord i d) * S (pairCoord d e) else 0

private theorem expansionTerm_eval (L : Tensor (Mat tests data)) (owner : Tensor (Flags data))
    (S : Tensor (Mat data (degree+1))) (segment : ℤ) (i : Fin tests) (e : Fin (degree+1)) :
    expansionTerm L owner S segment (pairCoord i e) = expandedCoeff L owner S segment i e := by
  unfold expansionTerm expandedCoeff
  simp_rw [sumMatrix, sumVector]
  change (∑ j : Fin tests, ∑ d : Fin data, ∑ f : Fin data, ∑ h : Fin data, ∑ k : Fin (degree+1),
    delta (owner (vecCoord f)) segment * L (pairCoord j d) * S (pairCoord h k) * delta i.val j.val *
      delta d.val f.val * delta d.val h.val * delta e.val k.val) = _
  simp only [delta_fin,mul_ite,mul_one,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp [delta_eq,ite_mul]

theorem traceResiduals_eval (L : Tensor (Mat tests data)) (owner : Tensor (Flags data))
    (B : Tensor (Mat tests degree)) (S : Tensor (Mat data (degree+1))) (segment : ℤ)
    (ε : ℝ) (i : Fin tests) (e : Fin (degree+1)) :
    ((traceResiduals tests data degree segment).eval
      (.cons L (.cons owner (.cons B (.cons S (.cons (fun _ => ε) .nil)))))).get .here (pairCoord i e) =
      ε - |shiftedCoeff B i e - expandedCoeff L owner S segment i e| := by
  change (∑ a : Coord [tests,degree+1], ∑ b : Coord [tests,degree+1], ∑ _ : Coord [],
    (ε - Real.sqrt ((shiftedTerm B a - expansionTerm L owner S segment b)^2)) *
      delta i.val (a 0).val * delta e.val (a 1).val * delta i.val (b 0).val * delta e.val (b 1).val) = _
  have scalarSum (z : ℝ) : (∑ _ : Coord [], z) = z := by simp [Coord]
  simp only [scalarSum]
  simp_rw [sumMatrix]
  change (∑ α : Fin tests, ∑ β : Fin (degree+1), ∑ γ : Fin tests, ∑ η : Fin (degree+1),
    (ε - Real.sqrt ((shiftedTerm B (pairCoord α β) - expansionTerm L owner S segment (pairCoord γ η))^2)) *
      delta i.val α.val * delta e.val β.val * delta i.val γ.val * delta e.val η.val) = _
  simp only [delta_fin,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Real.sqrt_sq_eq_abs,shiftedTerm_eval,expansionTerm_eval]

end
end AlpogeBuckmaster.Translation.CreditPatch
