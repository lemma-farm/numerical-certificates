import Certificate.CartesianPhaseHess
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

theorem cartesianPhaseRates_eval (m : ℤ) (av aw avw lv lw lvw s st tv : ℝ) :
    (cartesianPhaseRates m).eval (.cons (fun _ => av) (.cons (fun _ => aw)
      (.cons (fun _ => avw) (.cons (fun _ => lv) (.cons (fun _ => lw)
      (.cons (fun _ => lvw) (.cons (fun _ => s) (.cons (fun _ => st)
      (.cons (fun _ => tv) .nil))))))))) =
      .cons (fun _ => (m : ℝ)*av+s*lv) (.cons (fun _ => (m : ℝ)*aw+s*lw)
        (.cons (fun _ => (m : ℝ)*avw+s*lvw+st*tv*lw) .nil)) := by
  simp only [cartesianPhaseRates, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, selectTensors, Tuple.get, sumPositions, lookup, Expr.eval]
  simp [Coord]

theorem cartesianPhaseHess_eval (z : ℂ) (dv dw dvw : ℝ) :
    cartesianPhaseHess.eval
      (.cons (fun _ => z) (.cons (fun _ => dv) (.cons (fun _ => dw) (.cons (fun _ => dvw) .nil)))) =
      .cons (fun _ => z) (.cons (fun _ => z * (Complex.I * (dv : ℂ)))
        (.cons (fun _ => z * (Complex.I * (dw : ℂ)))
          (.cons (fun _ => z * (Complex.I * (dvw : ℂ) - (dv : ℂ)*(dw : ℂ))) .nil))) := by
  change Tuple.cons (F := Tensor) (a := C0) (fun _ => z)
    (.cons (a := C0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], z * (⟨0,dv⟩ : ℂ))
      (.cons (a := C0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], z * (⟨0,dw⟩ : ℂ))
        (.cons (a := C0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], z * (⟨-(dv*dw),dvw⟩ : ℂ)) .nil))) = _
  have imag (a : ℝ) : (⟨0,a⟩ : ℂ) = Complex.I * (a : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have mixed : (⟨-(dv*dw),dvw⟩ : ℂ) =
      Complex.I * (dvw : ℂ) - (dv : ℂ)*(dw : ℂ) := by
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  simp [Coord,imag,mixed]

end
end AlpogeBuckmaster.Translation.ProfileKey
