import Certificate.EnergyLeafLowSlots
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.EnergyLeaf
open NumericalCertificates
noncomputable section


abbrev axisCoord (j : Fin a) (k : Fin b) (p : Fin c) : Coord [a,b,c] :=
  Fin.cases j (pairCoord k p)

abbrev localCoeffCoord (i i' : Fin 12) (p : Fin a) (s : Fin b) : Coord [12,12,a,b] :=
  Fin.cases i (axisCoord i' p s)

abbrev slotGramCoord (i : Fin 12) (j l : Fin (q+1)) (i' : Fin 12)
    (j' l' : Fin (q+1)) : Coord [12,q+1,q+1,12,q+1,q+1] :=
  Fin.cases i (Fin.cases j (Fin.cases l (axisCoord i' j' l')))

def slotPowerMoment (a b : ℝ) (n : ℕ) : ℝ := (b^(n+1)-a^(n+1))/(n+1 : ℝ)

private def gate (a b : ℕ) : ℝ := ((if (a : ℤ)-b=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_fin (i j : Fin n) : gate i.val j.val = if i = j then 1 else 0 := by
  by_cases h : i=j <;> simp [gate,h,sub_eq_zero,show i.val = j.val ↔ i=j from Fin.ext_iff.symm]

private theorem sum_cons {a : Nat} {s : List Nat} {M : Type*} [AddCommMonoid M]
    (f : Coord (a::s) → M) : (∑ u, f u) = ∑ i : Fin a, ∑ v : Coord s, f (Fin.cases i v) := by
  let e : (Fin a × Coord s) ≃ Coord (a::s) :=
    ⟨fun p => Fin.cases p.1 p.2, fun u => (u 0, fun i => u i.succ),
      fun _ => rfl, fun u => by funext i; exact Fin.cases rfl (fun _ => rfl) i⟩
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

def axisPairing (coef : Tensor (BasisCoefficients q)) (lo hi : ℝ) (shift : ℕ)
    (j k : Fin (q+1)) (p : Fin (d+1)) : ℝ :=
  ∑ s : Fin (q+1), ∑ t : Fin (q+1), coef (pairCoord j s) * coef (pairCoord k t) *
    slotPowerMoment lo hi (s.val+t.val+p.val+shift)

private def scalarCoord : Coord [] := fun i => Fin.elim0 i

set_option maxHeartbeats 1500000 in
theorem axisSlotPairing_eval {Γ} (env : Tuple Tensor Γ)
    (coef : Slot Γ (BasisCoefficients q)) (lo hi : Slot Γ R0) (shift : ℕ)
    (j k : Fin (q+1)) (p : Fin (d+1)) :
    (axisSlotPairing q d shift coef lo hi).eval env (axisCoord j k p) =
      axisPairing (env.get coef) (env.get lo scalarCoord) (env.get hi scalarCoord) shift j k p := by
  let exp (s t : Fin (q+1)) := ((s.val : ℤ)+t.val+p.val+shift+1)
  change (∑ a : Coord [q+1,q+1], ∑ b : Coord [q+1,q+1],
      ∑ x : Coord [], ∑ y : Coord [],
        ((env.get coef a * env.get coef b) *
          ((env.get hi y ^ (exp (a 1) (b 1)).toNat -
            env.get lo x ^ (exp (a 1) (b 1)).toNat) / (exp (a 1) (b 1) : ℝ))) *
          gate j.val (a 0).val * gate k.val (b 0).val) = _
  simp_rw [sumMatrix]
  change (∑ i : Fin (q+1), ∑ s : Fin (q+1), ∑ i' : Fin (q+1), ∑ t : Fin (q+1),
      ∑ x : Coord [], ∑ y : Coord [],
        ((env.get coef (pairCoord i s) * env.get coef (pairCoord i' t)) *
          ((env.get hi y ^ (exp s t).toNat - env.get lo x ^ (exp s t).toNat) /
            (exp s t : ℝ))) * gate j.val i.val * gate k.val i'.val) = _
  have cast_exp (s t : Fin (q+1)) : exp s t = (s.val+t.val+p.val+shift+1 : ℕ) := by
    unfold exp
    push_cast
    rfl
  let _ : Subsingleton (Coord []) := ⟨fun a b => by funext i; exact Fin.elim0 i⟩
  simp_rw [cast_exp, Int.toNat_natCast, Int.cast_natCast, Fintype.sum_subsingleton _ scalarCoord]
  simp [gate_fin, mul_ite, Finset.sum_ite_irrel, axisPairing, slotPowerMoment]

def slotGramArgs (field : Tensor (LocalCoefficients dr dz))
    (rad height : Tensor (BasisCoefficients q)) (rLo rHi zLo zHi : ℝ) :
    Tuple Tensor [LocalCoefficients dr dz, BasisCoefficients q, BasisCoefficients q, R0,R0,R0,R0] :=
  .cons field (.cons rad (.cons height (.cons (fun _ => rLo) (.cons (fun _ => rHi)
    (.cons (fun _ => zLo) (.cons (fun _ => zHi) .nil))))))

set_option maxHeartbeats 1800000 in
theorem localSlotGram_eval (field : Tensor (LocalCoefficients dr dz))
    (rad height : Tensor (BasisCoefficients q)) (rLo rHi zLo zHi : ℝ) (i i' : Fin 12)
    (j l j' l' : Fin (q+1)) :
    ((localSlotGram q dr dz).eval (slotGramArgs field rad height rLo rHi zLo zHi)).get .here
      (slotGramCoord i j l i' j' l') =
      ∑ p : Fin (dr+1), ∑ s : Fin (dz+1), field (localCoeffCoord i i' p s) *
        ((axisPairing rad rLo rHi 1 j j' p * axisPairing height zLo zHi 0 l l' s : ℝ) : ℂ) := by
  let env := slotGramArgs field rad height rLo rHi zLo zHi
  let r := (axisSlotPairing q dr 1 (.next .here) (.next (.next (.next .here))) (.next (.next (.next (.next .here))))).eval env
  let z := (axisSlotPairing q dz 0 (.next (.next .here)) (.next (.next (.next (.next (.next .here))))) (.next (.next (.next (.next (.next (.next .here))))))).eval env
  let g (i j : ℕ) : ℂ := (gate i j : ℝ)
  change (∑ f : Coord [12,12,dr+1,dz+1], ∑ a : Coord [q+1,q+1,dr+1],
    ∑ b : Coord [q+1,q+1,dz+1], field f * ((r a * z b : ℝ) : ℂ) *
      g i.val (f 0).val * g i'.val (f 1).val *
      g j.val (a 0).val * g j'.val (a 1).val * g (f 2).val (a 2).val *
      g l.val (b 0).val * g l'.val (b 1).val * g (f 3).val (b 2).val) = _
  have g_fin {n} (i j : Fin n) : g i.val j.val = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simp [g, gate_fin, h]
  simp_rw [sum_cons (s := [12,dr+1,dz+1]), sum_cons (s := [dr+1,dz+1]),
    sum_cons (s := [q+1,dr+1]), sum_cons (s := [q+1,dz+1]), sumMatrix]
  change (∑ c : Fin 12, ∑ c' : Fin 12, ∑ p : Fin (dr+1), ∑ s : Fin (dz+1),
    ∑ u : Fin (q+1), ∑ v : Fin (q+1), ∑ a : Fin (dr+1),
    ∑ x : Fin (q+1), ∑ y : Fin (q+1), ∑ b : Fin (dz+1),
      field (localCoeffCoord c c' p s) * ((r (axisCoord u v a) * z (axisCoord x y b) : ℝ) : ℂ) *
      g i.val c.val * g i'.val c'.val *
      g j.val u.val * g j'.val v.val * g p.val a.val *
      g l.val x.val * g l'.val y.val * g s.val b.val) = _
  simp [g_fin, mul_ite, Finset.sum_ite_irrel]
  have hr (p : Fin (dr+1)) :
      r (axisCoord j j' p) = axisPairing rad rLo rHi 1 j j' p := axisSlotPairing_eval _ ..
  have hz (s : Fin (dz+1)) :
      z (axisCoord l l' s) = axisPairing height zLo zHi 0 l l' s := axisSlotPairing_eval _ ..
  simp_rw [hr, hz]

end

end AlpogeBuckmaster.Translation.EnergyLeaf
