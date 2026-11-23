import Certificate.ProfileKey
import Batteries.Tactic.OpenPrivate
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode
open private Parts streamReduced from Certificate.ProfileKey
open private sumPositions lookup from NumericalCertificates.Real
noncomputable section

private theorem sumScalar {M : Type*} [AddCommMonoid M] (v : M) :
    (∑ _ : Coord [], v) = v := by simp [Coord]

/-- The reduced axis components consume the value and actual two first partials
of the stream, together with the swirl value and the origin correction. -/
theorem streamReduced_eval (high : ℕ) (stream swirl : Tensor C3) (phase : Tensor C0)
    (slope t x : ℝ) (y : Tensor (Vec 3)) (r : Tensor R0) (axis : ℂ) (g dg : ℝ) :
    let input : Tuple Tensor (Parts ++ [C0,R0,R0]) :=
      .cons stream (.cons swirl (.cons phase (.cons (fun _ => slope) (.cons (fun _ => t)
        (.cons (fun _ => x) (.cons y (.cons r (.cons (fun _ => axis) (.cons (fun _ => g)
          (.cons (fun _ => dg) .nil))))))))))
    let f := stream (vecCoord 0) + axis * (↑(g*x : ℝ) : ℂ)
    let ft := stream (vecCoord 1) + axis * (↑(dg*x : ℝ) : ℂ)
    let fx := stream (vecCoord 2) + axis * (↑g : ℂ)
    let p := t*(1-t)^(high+1)
    let dp := (1-t)^(high+1) - (↑(high+1) : ℝ)*t*(1-t)^high
    (streamReduced high).eval input =
      .cons (fun _ => (↑p : ℂ) * ((↑(2*x : ℝ) : ℂ)*f - (↑(1-x^2 : ℝ) : ℂ)*fx))
        (.cons (fun _ => -((↑(t*(1-t) : ℝ) : ℂ)*((↑dp : ℂ)*f + (↑p : ℂ)*ft) +
          (⟨2,slope⟩ : ℂ)*(↑p : ℂ)*f))
          (.cons (fun _ => (↑p : ℂ)*swirl (vecCoord 0))
            (.cons phase (.cons (fun _ => x) (.cons y (.cons r .nil)))))) := by
  intro input f ft fx p dp
  dsimp only [input]
  conv_lhs => cbv
  dsimp only [TensorMap.eval, Step.eval, selectTensors, Tuple.get, Expr.eval, sumPositions, lookup]
  have coord (j : Fin 3) (i : Fin 1) : (vecCoord j i).val = j.val := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  simp only [Tuple.get, sumScalar, sumVector, Fin.sum_univ_three, coord]
  norm_num [f, ft, fx, p, dp]

end
end AlpogeBuckmaster.Translation.ProfileKey
