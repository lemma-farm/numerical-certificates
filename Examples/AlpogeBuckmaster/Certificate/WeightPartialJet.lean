import Certificate.PlaneJoins

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode PlaneJoins Splines

private def weightedPower (d o : ℕ) (p : Expr V .int) (t : Expr V .real) : Expr V .real :=
  let a := derivativeAt (.integer d) 0 (1-t)
  let b := derivativeAt (.integer d) 1 (1-t)
  let c := derivativeAt (.integer d) 2 (1-t)
  match o with
  | 0 => a * derivativeAt p 0 t
  | 1 => a * derivativeAt p 1 t - b * derivativeAt p 0 t
  | _ => a * derivativeAt p 2 t - 2*b*derivativeAt p 1 t + c*derivativeAt p 0 t

private def weightPartial (c : Slot Γ (Coeffs nt nx dt dx)) (t x : Slot Γ R0)
    (i : Fin nt) (j : Fin nx) (decay ot ox : ℕ) : Step Γ R0 :=
  ∑ᵀ over [c[a,b,p,q] as z,t,x] =>
    δ[a,.integer i.val] * δ[b,.integer j.val] * z.re *
      (weightedPower decay ot p t * derivativeAt q ox x)

private def partialMap (decay ot ox : ℕ) (i : Fin nt) (j : Fin nx) :
    TensorMap [Coeffs nt nx dt dx,R0,R0] [R0] :=
  tensorMap [c,t,x] =>
    letTensor v : R0 := weightPartial c t x i j decay ot ox;
    yieldTensors [v]

/-- Value and first and second chart partials of the fixed weighted polynomial. -/
def weightPartialJet (decay : ℕ) (i : Fin nt) (j : Fin nx) :
    TensorMap [Coeffs nt nx dt dx,R0,R0] [R0,R0,R0,R0,R0,R0] :=
  (partialMap decay 0 0 i j).pairMaps
    ((partialMap decay 1 0 i j).pairMaps
      ((partialMap decay 0 1 i j).pairMaps
        ((partialMap decay 2 0 i j).pairMaps
          ((partialMap decay 1 1 i j).pairMaps (partialMap decay 0 2 i j)))))

end AlpogeBuckmaster.Translation.WeightEnclosure
