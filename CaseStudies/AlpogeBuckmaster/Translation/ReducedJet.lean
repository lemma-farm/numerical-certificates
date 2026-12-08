import Certificate.ReducedJet
import Translation.JetInteriorCalculus
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.ReducedJet
open NumericalCertificates RealNode
open ProfileKey (C0 C3)
open private constant negate addValues multiply power pack from Certificate.ReducedJet
noncomputable section

abbrev AtomValues := Source → ℕ → ℕ → ℂ

def Formula.value (v : AtomValues) : Formula → ℂ
  | .integer z => z
  | .imaginary m => Complex.I / (m : ℂ)
  | .source s a b => v s a b
  | .neg u => -u.value v
  | .add u w => u.value v + w.value v
  | .mul u w => u.value v * w.value v
  | .pow u n => (u.value v)^n

theorem Formula.value_pow (v : AtomValues) (u : Formula) (n : ℕ) :
    (u^n).value v = (u.value v)^n := rfl

def Formula.atoms : Formula → List (Source × ℕ × ℕ)
  | .integer _ | .imaginary _ => []
  | .source s a b => [(s,a,b)]
  | .neg u | .pow u _ => u.atoms
  | .add u v | .mul u v => u.atoms ++ v.atoms

private def scalar (v : Tuple Tensor [C0]) : ℂ := v.get .here (fun i => Fin.elim0 i)

private theorem scalar_repr (v : Tuple Tensor [C0]) : v = .cons (fun _ => scalar v) .nil := by
  cases v with
  | cons v tail =>
    cases tail
    apply congrArg (fun a : Tensor C0 => Tuple.cons a .nil)
    funext i
    unfold scalar
    exact congrArg v (funext fun j => Fin.elim0 j)

private theorem sum0 (a : ℂ) : (∑ _ : Coord [], a) = a := by simp [Coord]

private theorem negate_eval (a : Tuple Tensor [C0]) :
    scalar (negate.eval a) = -scalar a := by
  have h := scalar_repr a
  conv_lhs => rw [h]
  change (∑ _ : Coord [], -scalar a) = _
  rw [sum0]

private theorem add_eval (a b : Tuple Tensor [C0]) :
    scalar (addValues.eval (a.append b)) = scalar a + scalar b := by
  cases a with
  | cons A ta =>
    cases ta
    cases b with
    | cons B tb =>
      cases tb
      change (∑ u : Coord [], ∑ v : Coord [], (A u + B v)) = A (fun i => i.elim0) + B (fun i => i.elim0)
      have he (u : Coord []) : u = fun i => i.elim0 := funext fun i => i.elim0
      simp only [he, sum0]


private theorem multiply_eval (a b : Tuple Tensor [C0]) :
    scalar (multiply.eval (a.append b)) = scalar a * scalar b := by
  have ha := scalar_repr a
  have hb := scalar_repr b
  conv_lhs => rw [ha,hb]
  change (∑ _ : Coord [], ∑ _ : Coord [], scalar a * scalar b) = _
  simp only [sum0]

private theorem power_eval (a : Tuple Tensor [C0]) (n : ℕ) :
    scalar ((power n).eval a) = scalar a ^ n := by
  have h := scalar_repr a
  conv_lhs => rw [h]
  change (∑ _ : Coord [], scalar a ^ n) = _
  rw [sum0]

theorem Formula.compile_eval (f : Formula) (inputs : Source → ℕ → ℕ → TensorMap Γ [C0])
    (q : Tuple Tensor Γ) :
    ((f.compile inputs).eval q).get .here (fun i => Fin.elim0 i) =
      f.value (fun s a b => ((inputs s a b).eval q).get .here (fun i => Fin.elim0 i)) := by
  change scalar ((f.compile inputs).eval q) = f.value _
  induction f with
  | integer z =>
    rfl
  | imaginary m =>
    change (⟨0,1/(m:ℝ)⟩ : ℂ) = Complex.I/(m:ℂ)
    rw [← Complex.ofReal_intCast]
    apply Complex.ext
    · rw [Complex.div_ofReal_re, Complex.I_re, zero_div]
    · rw [Complex.div_ofReal_im, Complex.I_im]
  | source s a b => rfl
  | neg u hu =>
    rw [Formula.compile, TensorMap.pipeMaps_eval, negate_eval]
    exact congrArg Neg.neg hu
  | add u v hu hv =>
    rw [Formula.compile, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, add_eval]
    exact congrArg₂ (·+·) hu hv
  | mul u v hu hv =>
    rw [Formula.compile, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, multiply_eval]
    exact congrArg₂ (·*·) hu hv
  | pow u n hu =>
    rw [Formula.compile, TensorMap.pipeMaps_eval, power_eval]
    exact congrArg (fun t : ℂ => t ^ n) hu

private def gate (i j : Fin 3) : ℂ := ((if (i.val : ℤ)-j.val=0 then 1 else 0 : ℤ) : ℂ)

set_option maxHeartbeats 800000 in
private theorem pack_eval (a b c : Tuple Tensor [C0]) (i : Fin 3) :
    (pack.eval (a.append (b.append c))).get .here (vecCoord i) = ![scalar a,scalar b,scalar c] i := by
  have ha := scalar_repr a
  have hb := scalar_repr b
  have hc := scalar_repr c
  conv_lhs => rw [ha,hb,hc]
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (gate i 0 * scalar a + gate i 1 * scalar b + gate i 2 * scalar c)) = _
  simp only [sum0]
  fin_cases i <;> norm_num [gate]

set_option maxHeartbeats 1200000 in
theorem evaluate_eval (f : Fin 3 → Formula) (inputs : Source → ℕ → ℕ → TensorMap Γ [C0])
    (dt dx : ℕ) (q : Tuple Tensor Γ) (i : Fin 3) :
    ((evaluate f inputs dt dx).eval q).get .here (vecCoord i) =
      ((f i).mixed dt dx).value (fun s a b => ((inputs s a b).eval q).get .here (fun j => Fin.elim0 j)) := by
  unfold evaluate
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval, pack_eval]
  fin_cases i <;> exact Formula.compile_eval _ inputs q

def AtomsFollow (f : Formula) (v : ℝ → AtomValues) (τ dt dx : ℝ) : Prop :=
  ∀ s a b, (s,a,b) ∈ f.atoms → HasDerivAt (fun u => v u s a b)
    ((dt : ℂ)*v τ s (a+1) b + (dx : ℂ)*v τ s a (b+1)) τ

/-- Differentiation along an arbitrary chart curve follows the same symbolic
product rule as the finite evaluator. Only atoms used by the formula need derivatives. -/
theorem Formula.hasDerivAt_value (f : Formula) (v : ℝ → AtomValues) (τ dt dx : ℝ)
    (ok : AtomsFollow f v τ dt dx) :
    HasDerivAt (fun u => f.value (v u))
      ((dt : ℂ)*(f.partial .radial).value (v τ) + (dx : ℂ)*(f.partial .height).value (v τ)) τ := by
  induction f with
  | integer z =>
    change HasDerivAt (fun _ : ℝ => (z:ℂ)) ((dt:ℂ)*0+(dx:ℂ)*0) τ
    simpa using! hasDerivAt_const τ (z:ℂ)
  | imaginary m =>
    change HasDerivAt (fun _ : ℝ => Complex.I/(m:ℂ)) ((dt:ℂ)*0+(dx:ℂ)*0) τ
    simpa using! hasDerivAt_const τ (Complex.I/(m:ℂ))
  | source s a b =>
    exact ok s a b (by simp [Formula.atoms])
  | neg u ih =>
    have d := ih (fun s a b h => ok s a b h)
    convert d.neg using 1 <;> try rfl
    symm
    change -((dt:ℂ)*(u.partial .radial).value (v τ) + (dx:ℂ)*(u.partial .height).value (v τ)) =
      (dt:ℂ)*(-(u.partial .radial).value (v τ)) + (dx:ℂ)*(-(u.partial .height).value (v τ))
    ring
  | add u w hu hw =>
    have du := hu (fun s a b h => ok s a b (List.mem_append_left _ h))
    have dw := hw (fun s a b h => ok s a b (List.mem_append_right _ h))
    convert du.fun_add dw using 1 <;> try rfl
    symm
    change (dt:ℂ)*(u.partial .radial).value (v τ) + (dx:ℂ)*(u.partial .height).value (v τ) +
      ((dt:ℂ)*(w.partial .radial).value (v τ) + (dx:ℂ)*(w.partial .height).value (v τ)) =
      (dt:ℂ)*((u.partial .radial).value (v τ)+(w.partial .radial).value (v τ)) +
      (dx:ℂ)*((u.partial .height).value (v τ)+(w.partial .height).value (v τ))
    ring
  | mul u w hu hw =>
    have du := hu (fun s a b h => ok s a b (List.mem_append_left _ h))
    have dw := hw (fun s a b h => ok s a b (List.mem_append_right _ h))
    convert du.mul dw using 1 <;> try rfl
    symm
    change _ = (dt:ℂ)*((u.partial .radial).value (v τ)*w.value (v τ)
      + u.value (v τ)*(w.partial .radial).value (v τ)) +
      (dx:ℂ)*((u.partial .height).value (v τ)*w.value (v τ)
      + u.value (v τ)*(w.partial .height).value (v τ))
    ring

  | pow u n ih =>
    have d := ih (fun s a b h => ok s a b h)
    cases n with
    | zero =>
      simpa [Formula.value, Formula.partial] using! hasDerivAt_const τ (1 : ℂ)
    | succ n =>
      have h := d.fun_pow (n+1)
      convert h using 1 <;> try rfl
      simp only [Formula.partial, Formula.value, Nat.add_sub_cancel, Int.cast_add, Int.cast_one,
        Int.cast_natCast, Nat.cast_add, Nat.cast_one, Formula.value_pow]
      ring

end
end AlpogeBuckmaster.Translation.ReducedJet
