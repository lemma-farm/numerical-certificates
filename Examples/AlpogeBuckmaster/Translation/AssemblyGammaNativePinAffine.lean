import Certificate.AssemblyGammaNativePinAffine
import Translation.AssemblyGammaPolynomials
import Translation.PlaneJoins
import Mathlib.Data.Nat.Choose.Sum

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode PlaneJoins MvPolynomial
open InstanceDataPins (Coefficients)
open Breakdown.CellCert.CellAnalysis
open private axisEntry axisTable from Certificate.AssemblyGammaNativePinAffine
open private ref from Translation.AssemblyGammaPolynomials
open private lookup from NumericalCertificates.Real
open private scalarSlot from NumericalCertificates.DSL
noncomputable section

private def affineCoefficient (lo hi : ℝ) (a i : ℕ) : ℝ :=
  (a.choose i : ℝ) * (-(lo+hi)/(hi-lo))^(a-i) * (2/(hi-lo))^i

/-- Square table of physical coefficients after the affine substitution. -/
def referencePhysicalCoefficients (box : CellBox) (f : Tensor (Coefficients d)) :
    Tensor (Coefficients d) := fun p =>
  ∑ a : Fin (d+1), ∑ b : Fin (d+1), f (pairCoord a b) *
    ((affineCoefficient box.r₁ box.r₂ a.val (p 0).val *
      affineCoefficient box.z₁ box.z₂ b.val (p 1).val : ℝ) : ℂ)

private theorem axisEntry_eval (env : ∀ {k}, V k → Scalar k)
    (a i : Expr V .int) (lo hi : Expr V .real) (p q : Fin (d+1))
    (hp : a.eval env = (p.val : ℤ)) (hq : i.eval env = (q.val : ℤ)) :
    (axisEntry d a i lo hi).eval env = affineCoefficient (lo.eval env) (hi.eval env) p.val q.val := by
  simp only [axisEntry, Expr.eval_sumRange]
  have expand (s t : ℕ) :
      (δ[a, .integer s] * δ[i, .integer t] *
        JetSpline.affinePower s t (-(lo+hi)/(hi-lo)) (2/(hi-lo)) : Expr V .real).eval env =
        (if p.val = s then 1 else 0) * (if q.val = t then 1 else 0) *
          affineCoefficient (lo.eval env) (hi.eval env) s t := by
    change (((if a.eval env - (s : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) *
      ((if i.eval env - (t : ℤ) = 0 then 1 else 0 : ℤ) : ℝ)) *
      (((s.choose t : ℤ) : ℝ) * (-(lo.eval env+hi.eval env)/(hi.eval env-lo.eval env))^(s-t) *
        (2/(hi.eval env-lo.eval env))^t) = _
    simp only [hp,hq,sub_eq_zero,Int.natCast_inj,apply_ite (Int.cast : ℤ → ℝ),Int.cast_one,
      Int.cast_zero,Int.cast_natCast,affineCoefficient]
  simp_rw [expand]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.mem_range,p.isLt,q.isLt,ite_true]

private theorem axisTable_eval (d : ℕ) (lo hi : Slot Γ R0) (env : Tuple Tensor Γ)
    (l h : ℝ) (hl : env.get lo = fun _ => l) (hh : env.get hi = fun _ => h)
    (p q : Fin (d+1)) :
    (axisTable d lo hi).eval env (pairCoord p q) = affineCoefficient l h p.val q.val := by
  change (∑ u : Coord [], ∑ v : Coord [], _) = _
  trans (∑ u : Coord [], ∑ v : Coord [], affineCoefficient l h p.val q.val)
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    change (axisEntry d _ _ _ _).eval _ = _
    rw [axisEntry_eval _ _ _ _ _ p q rfl rfl]
    simp only [Expr.eval, lookup, selectTensors, Tuple.get, scalarSlot, hl, hh]
  · simp [Coord]

private theorem gate_fin (p q : Fin n) :
    gate (k := .complex) p.val q.val = if p = q then 1 else 0 := by
  simp only [gate_complex, Fin.ext_iff]

theorem referenceToPhysical_eval (box : CellBox) (f : Tensor (Coefficients d)) :
    (referenceToPhysical d).eval (.cons f (.cons (fun _ => box.r₁) (.cons (fun _ => box.r₂)
      (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil))))) =
      .cons (referencePhysicalCoefficients box f) .nil := by
  let env : Tuple Tensor [Coefficients d,R0,R0,R0,R0] :=
    .cons f (.cons (fun _ => box.r₁) (.cons (fun _ => box.r₂)
      (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil))))
  let R := (axisTable d Slot.here.next Slot.here.next.next).eval env
  let Z := (axisTable d Slot.here.next.next.next.next Slot.here.next.next.next.next.next).eval (.cons R env)
  let H (o : Coord [d+1,d+1]) : ℂ :=
    ∑ p : Coord [d+1,d+1], ∑ r : Coord [d+1,d+1], ∑ z : Coord [d+1,d+1],
      f p * ((R r * Z z : ℝ) : ℂ) *
        gate (k := .complex) (p 0).val (r 0).val * gate (k := .complex) (o 0).val (r 1).val *
        gate (k := .complex) (p 1).val (z 0).val * gate (k := .complex) (o 1).val (z 1).val
  change (Tuple.cons H .nil : Tuple Tensor [Coefficients d]) = _
  apply congrArg (fun G : Tensor (Coefficients d) => Tuple.cons G .nil)
  funext o
  let i : Fin (d+1) := o 0
  let j : Fin (d+1) := o 1
  have hr (p q : Fin (d+1)) : R (pairCoord p q) =
      affineCoefficient box.r₁ box.r₂ p.val q.val := axisTable_eval _ _ _ env _ _ rfl rfl p q
  have hz (p q : Fin (d+1)) : Z (pairCoord p q) =
      affineCoefficient box.z₁ box.z₂ p.val q.val := axisTable_eval _ _ _ (.cons R env) _ _ rfl rfl p q
  simp_rw [H,sumMatrix]
  change (∑ a : Fin (d+1), ∑ b : Fin (d+1), ∑ p : Fin (d+1), ∑ q : Fin (d+1),
      ∑ s : Fin (d+1), ∑ t : Fin (d+1),
      f (pairCoord a b) * ((R (pairCoord p q) * Z (pairCoord s t) : ℝ) : ℂ) *
        gate (k := .complex) a.val p.val * gate (k := .complex) i.val q.val *
        gate (k := .complex) b.val s.val * gate (k := .complex) j.val t.val) =
      ∑ a : Fin (d+1), ∑ b : Fin (d+1), f (pairCoord a b) *
        ((affineCoefficient box.r₁ box.r₂ a.val i.val *
          affineCoefficient box.z₁ box.z₂ b.val j.val : ℝ) : ℂ)
  simp only [gate_fin,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,hr,hz]

private theorem ref_pow (lo hi : ℝ) (axis : Fin 2) (a : Fin (d+1)) :
    ref axis lo hi ^ a.val = ∑ i : Fin (d+1), C (affineCoefficient lo hi a.val i.val : ℂ) * X axis ^ i.val := by
  have expand : ref axis lo hi =
      C ((2/(hi-lo) : ℝ) : ℂ) * X axis + C ((-(lo+hi)/(hi-lo) : ℝ) : ℂ) := by
    simp only [ref, sub_mul, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_ofNat, map_mul, map_neg, map_add]
    ring
  rw [expand,add_pow,Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    C (affineCoefficient lo hi a.val i : ℂ) * X axis ^ i)]
  calc
    _ = ∑ i ∈ Finset.range (d+1),
        (C ((2/(hi-lo) : ℝ) : ℂ) * X axis)^i *
          C ((-(lo+hi)/(hi-lo) : ℝ) : ℂ)^(a.val-i) * (a.val.choose i : Poly) := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      have h : a.val < i := by simp only [Finset.mem_range, not_lt] at hi; omega
      simp [Nat.choose_eq_zero_of_lt h]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [affineCoefficient,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
        map_mul,map_pow,map_natCast,mul_pow]
      ring

theorem referencePhysicalCoefficients_poly (box : CellBox) (f : Tensor (Coefficients d)) :
    physical (fun i j => referencePhysicalCoefficients box f (pairCoord i j)) =
      reference box (fun i j => f (pairCoord i j)) := by
  unfold physical reference
  simp_rw [ref_pow (d := d), Finset.mul_sum, Finset.sum_mul]
  have commute (A : Fin (d+1) → Fin (d+1) → Fin (d+1) → Fin (d+1) → Poly) :
      (∑ i, ∑ j, ∑ a, ∑ b, A i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, A i j a b := by
    calc
      _ = ∑ x : Fin (d+1) × Fin (d+1), ∑ y : Fin (d+1) × Fin (d+1),
          A x.1 x.2 y.1 y.2 := by simp only [Fintype.sum_prod_type]
      _ = ∑ y : Fin (d+1) × Fin (d+1), ∑ x : Fin (d+1) × Fin (d+1),
          A x.1 x.2 y.1 y.2 := Finset.sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  simp only [referencePhysicalCoefficients]
  change (∑ i : Fin (d+1), ∑ j : Fin (d+1),
    C (∑ a : Fin (d+1), ∑ b : Fin (d+1), f (pairCoord a b) *
      ((affineCoefficient box.r₁ box.r₂ a.val i.val *
        affineCoefficient box.z₁ box.z₂ b.val j.val : ℝ) : ℂ)) * monomial i.val j.val) = _
  simp_rw [map_sum,Finset.sum_mul]
  rw [commute]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [monomial,Complex.ofReal_mul,map_mul]
  ring

end
end AlpogeBuckmaster.Translation.AssemblyGamma
