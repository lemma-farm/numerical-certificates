import Translation.ReducedJet

namespace AlpogeBuckmaster.Translation.ReducedJet
noncomputable section

private theorem Formula.partial_neg (a : Axis) (u : Formula) : (-u).partial a = -(u.partial a) := rfl
private theorem Formula.partial_add (a : Axis) (u v : Formula) :
    (u+v).partial a = u.partial a+v.partial a := rfl
private theorem Formula.partial_mul (a : Axis) (u v : Formula) :
    (u*v).partial a = u.partial a*v+u*v.partial a := rfl
private theorem Formula.partial_pow (a : Axis) (u : Formula) (n : ℕ) :
    (u^(n+1)).partial a = .integer (n+1)*u^n*u.partial a := rfl
private theorem Formula.value_neg (v : AtomValues) (a : Formula) : (-a).value v = -a.value v := rfl
private theorem Formula.value_add (v : AtomValues) (a b : Formula) : (a+b).value v = a.value v+b.value v := rfl
private theorem Formula.value_mul (v : AtomValues) (a b : Formula) : (a*b).value v = a.value v*b.value v := rfl
private theorem Formula.partial_pow_zero (a : Axis) (u : Formula) : (u^0).partial a = 0 := rfl

/-- The two compact chart partials commute in the formal jet, using the
same indexed mixed derivative whenever they reach an input atom. -/
theorem Formula.partial_commute_value (f : Formula) (v : AtomValues) :
    ((f.partial .radial).partial .height).value v =
      ((f.partial .height).partial .radial).value v := by
  induction f with
  | integer _ | imaginary _ | source _ _ _ => rfl
  | neg u ih =>
    exact congrArg Neg.neg ih
  | add u w hu hw =>
    exact congrArg₂ (·+·) hu hw
  | mul u w hu hw =>
    change (((u*w).partial .radial).partial .height).value v =
      (((u*w).partial .height).partial .radial).value v
    simp only [Formula.partial_mul, Formula.partial_add, Formula.value_mul, Formula.value_add, hu, hw]
    ring
  | pow u n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (((u^(n+1)).partial .radial).partial .height).value v =
        (((u^(n+1)).partial .height).partial .radial).value v
      cases n with
      | zero =>
        simp only [Formula.partial_pow, Formula.partial_mul, Formula.partial_pow_zero, Formula.partial,
          Formula.value_add, Formula.value_pow, Formula.value, pow_zero, ih, Int.cast_natCast, Nat.cast_zero,
          Int.cast_ofNat, zero_mul, mul_zero, zero_add]
        norm_num
      | succ n =>
        simp only [Formula.partial_pow, Formula.partial_mul, Formula.partial,
          Formula.value_add, Formula.value_mul, Formula.value_pow, Formula.value,
          ih, zero_mul, mul_zero, zero_add]
        ring

/-- The mixed directional derivative propagates through the two chart
directions, including the mixed derivatives of the coordinate functions. -/
theorem Formula.directional_hasDerivAt (f : Formula) (v : ℝ → AtomValues)
    {τ tw xw tvw xvw : ℝ} {tv xv : ℝ → ℝ}
    (dT : HasDerivAt tv tvw τ) (dX : HasDerivAt xv xvw τ)
    (ht : AtomsFollow (f.partial .radial) v τ tw xw)
    (hx : AtomsFollow (f.partial .height) v τ tw xw) :
    let T := f.partial .radial
    let X := f.partial .height
    HasDerivAt (fun s => (tv s : ℂ)*T.value (v s) + (xv s : ℂ)*X.value (v s))
      (((tv τ*tw : ℝ) : ℂ)*((T.partial .radial).value (v τ)) +
       ((tv τ*xw+xv τ*tw : ℝ) : ℂ)*((T.partial .height).value (v τ)) +
       ((xv τ*xw : ℝ) : ℂ)*((X.partial .height).value (v τ)) +
       (tvw : ℂ)*T.value (v τ) + (xvw : ℂ)*X.value (v τ)) τ := by
  intro T X
  have a := T.hasDerivAt_value v τ tw xw ht
  have b := X.hasDerivAt_value v τ tw xw hx
  convert (dT.ofReal_comp.mul a).fun_add (dX.ofReal_comp.mul b) using 1
  rw [show (X.partial .radial).value (v τ) = (T.partial .height).value (v τ) from
    (f.partial_commute_value _).symm]
  push_cast
  ring

end
end AlpogeBuckmaster.Translation.ReducedJet
