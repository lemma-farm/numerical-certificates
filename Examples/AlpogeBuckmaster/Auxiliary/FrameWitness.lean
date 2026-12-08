import Certificate.Frame
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.Frame
open NumericalCertificates RealNode
noncomputable section

def decode (w : Tensor (Data k)) (p : Fin 2) : Tensor (Mat k k) :=
  (plane (.here : Slot [Data k] (Data k)) p).eval (.cons w .nil)

private def discrepancy (w : Tensor (Data k)) (u : Coord [k,k]) : ℝ :=
  ((matmul k k k).eval (.cons (decode w 0) (.cons (decode w 1) .nil))).get .here u -
    ((if (u 0).val - ((u 1).val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ)

private theorem plane_eval (x : Tuple Tensor Γ) (s : Slot Γ (Data k)) (p : Fin 2) :
    (plane s p).eval x = decode (x.get s) p := by rfl

private theorem product_eval (x : Tuple Tensor Γ) (a b : Slot Γ (Mat k k)) :
    (product a b).eval x =
      ((matmul k k k).eval (.cons (x.get a) (.cons (x.get b) .nil))).get .here := by rfl

private theorem error_eval (x : Tuple Tensor Γ) (ab : Slot Γ (Mat k k)) (u : Coord []) :
    (errorSq ab).eval x u = ∑ ij : Coord [k,k],
      (x.get ab ij - ((if (ij 0).val - ((ij 1).val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ))^2 := by rfl

private theorem residual_eval (w : Tensor (Data k)) (ε : ℝ) (u : Coord []) :
    ((certificate k).conclusion.residuals.eval (.cons w (.cons (fun _ => ε) .nil))).get .here u =
      ε - ∑ ij, (discrepancy w ij)^2 := by
  let env : Tuple Tensor [Data k,R0] := Tuple.cons w (Tuple.cons (fun _ : Coord [] => ε) (.nil : Tuple Tensor []))
  let a := (plane (.here : Slot [Data k,R0] _) 0).eval env
  let b := (plane (.next .here : Slot [Mat k k,Data k,R0] _) 1).eval (.cons a env)
  let ab := (product (.next .here) .here).eval (.cons b (.cons a env))
  let e := (errorSq .here).eval (.cons ab (.cons b (.cons a env)))
  change (∑ _ : Coord [], ∑ v : Coord [], (ε - e v)) = _
  have he (v : Coord []) : e v = ∑ ij, (discrepancy w ij)^2 := by
    dsimp only [e]
    rw [error_eval]
    change (∑ ij : Coord [k,k], (ab ij - _)^2) = _
    dsimp only [ab]
    rw [product_eval]
    change (∑ ij : Coord [k,k], (((matmul k k k).eval (.cons a (.cons b .nil))).get .here ij - _)^2) = _
    dsimp only [a, b]
    simp only [plane_eval]
    rfl
  simp [he, Coord]

/-- Both matrices come from the same numerical witness. -/
theorem decoded_frame_unit (w : (certificate k).witness) :
    IsUnit (frameMatrix (decode w.val 0)) := by
  have herr (ε : ℝ) (hε : 0 < ε) : 0 < ε - ∑ ij, (discrepancy w.val ij)^2 := by
    let xs : Tuple Tensor [R0] := .cons (fun _ => ε) .nil
    have hp : (certificate k).premise.Mem w.val xs := ⟨fun _ => hε,trivial⟩
    have hc := (w.property xs hp).1 (fun i => Fin.elim0 i)
    exact (residual_eval w.val ε _ ▸ hc : 0 < ε - ∑ ij, (discrepancy w.val ij)^2)
  have hz : (∑ ij, (discrepancy w.val ij)^2) = 0 := by
    by_contra h
    have hh := herr _ (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h))
    simp at hh
  apply frame_unit_of_inverse_residual (decode w.val 0) (decode w.val 1)
  intro ε hε i j
  have h := Finset.single_le_sum (f := fun ij => (discrepancy w.val ij)^2)
    (fun ij _ => sq_nonneg _) (Finset.mem_univ (pairCoord i j))
  rw [hz] at h
  have hd : discrepancy w.val (pairCoord i j) = 0 := by nlinarith
  have hg : ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ) =
      (if i = j then 1 else 0) := by
    by_cases e : i = j
    · simp [e]
    · simp [sub_eq_zero, e, show i.val ≠ j.val from fun h => e (Fin.ext h)]
  change _ - ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ) = 0 at hd
  rw [hg] at hd
  simpa [hd] using hε

end
end AlpogeBuckmaster.Translation.Frame
