import Certificate.ReducedJet
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.ReducedJet
open NumericalCertificates RealNode ComplexNode.CoordinateEvaluation
open ProfileKey (C3)
noncomputable section

set_option maxHeartbeats 900000 in
/-- The chart jet chain rule is a finite contraction of its six chart entries
with the two first coordinate slopes and their mixed slope. -/
theorem directional_eval (u ut ux utt utx uxx : Tensor C3)
    (tv xv tw xw tvw xvw : ℝ) :
    directional.eval (.cons u (.cons ut (.cons ux (.cons utt (.cons utx (.cons uxx
      (.cons (fun _ => tv) (.cons (fun _ => xv) (.cons (fun _ => tw) (.cons (fun _ => xw)
        (.cons (fun _ => tvw) (.cons (fun _ => xvw) .nil)))))))))))) =
      .cons u
        (.cons (fun p => (tv : ℂ)*ut p+(xv : ℂ)*ux p)
        (.cons (fun p => (tw : ℂ)*ut p+(xw : ℂ)*ux p)
        (.cons (fun p => ((tv*tw : ℝ):ℂ)*utt p+((tv*xw+xv*tw : ℝ):ℂ)*utx p+
          ((xv*xw : ℝ):ℂ)*uxx p+(tvw : ℂ)*ut p+(xvw : ℂ)*ux p) .nil))) := by
  let first (a b : ℝ) (p : Coord [3]) : ℂ :=
    ∑ j : Coord [3], ∑ k : Coord [3], ∑ _ : Coord [], ∑ _ : Coord [],
      ((a : ℂ)*ut j+(b : ℂ)*ux k) * (gate (p 0) (ComplexNode.CoordinateEvaluation.axis j) : ℂ) * (gate (p 0) (ComplexNode.CoordinateEvaluation.axis k) : ℂ)
  let second (p : Coord [3]) : ℂ :=
    ∑ j : Coord [3], ∑ k : Coord [3], ∑ l : Coord [3], ∑ m : Coord [3], ∑ n : Coord [3],
      ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
        (((tv*tw : ℝ):ℂ)*utt l+((tv*xw+xv*tw : ℝ):ℂ)*utx m+
          ((xv*xw : ℝ):ℂ)*uxx n+(tvw : ℂ)*ut j+(xvw : ℂ)*ux k)
        * (gate (p 0) (ComplexNode.CoordinateEvaluation.axis j) : ℂ) * (gate (p 0) (ComplexNode.CoordinateEvaluation.axis k) : ℂ) * (gate (p 0) (ComplexNode.CoordinateEvaluation.axis l) : ℂ)
        * (gate (p 0) (ComplexNode.CoordinateEvaluation.axis m) : ℂ) * (gate (p 0) (ComplexNode.CoordinateEvaluation.axis n) : ℂ)
  change Tuple.cons (F := Tensor) (a := C3) u (.cons (a:=C3) (first tv xv) (.cons (a:=C3) (first tw xw)
    (.cons (a:=C3) second .nil))) = _
  have f (a b : ℝ) (p : Coord [3]) : first a b p = (a : ℂ)*ut p+(b : ℂ)*ux p := by
    have eta : vecCoord (p 0) = p := by
      funext i
      have h : i = 0 := Fin.eq_zero (show Fin 1 from i)
      subst i
      rfl
    simp only [first,sum_scalar,sum_gate_vec,eta]
  have g (p : Coord [3]) : second p =
      ((tv*tw : ℝ):ℂ)*utt p+((tv*xw+xv*tw : ℝ):ℂ)*utx p+
        ((xv*xw : ℝ):ℂ)*uxx p+(tvw : ℂ)*ut p+(xvw : ℂ)*ux p := by
    have eta : vecCoord (p 0) = p := by
      funext i
      have h : i = 0 := Fin.eq_zero (show Fin 1 from i)
      subst i
      rfl
    simp only [second,sum_scalar,sum_gate_vec,eta]
  rw [funext (f tv xv),funext (f tw xw),funext g]

end
end AlpogeBuckmaster.Translation.ReducedJet
