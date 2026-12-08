import Certificate.PressureTensorSpline
import Translation.ChartStepLookup
import Translation.PressureEvaluationTables

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode PlaneJoins
open ProfileKey (C0)
open Splines (derivativeAt jetValue)
open WeightEnclosure (stepIndex)
open private splineJetComponent from Certificate.PressureTensorSpline
open private derivativeAt_eval from Auxiliary.HalfJoinResiduals
open private stepIndex_eval zeroMask zeroMask_eq from Translation.ChartStepLookup
noncomputable section

private theorem splineJetComponent_eval {f : FieldLayout} (c : Slot Γ (FieldCoeffs f))
    (ti xi t x : Slot Γ R0) (env : Tuple Tensor Γ) (o : Coord [])
    (i : Fin f.nt) (j : Fin f.nx) (ot ox : ℕ)
    (ht : env.get ti o = (i.val : ℝ)) (hx : env.get xi o = (j.val : ℝ)) :
    (splineJetComponent c ti xi t x ot ox).eval env o =
      ∑ p : Fin (f.dt+1), ∑ q : Fin (f.dx+1), env.get c (coeffCoord i j p q) *
        ((jetValue ot p.val (env.get t o) * jetValue ox q.val (env.get x o) : ℝ) : ℂ) := by
  let term (u : Coord [f.nt,f.nx,f.dt+1,f.dx+1]) (a b d e : Coord []) : ℂ :=
    env.get c u * ((zeroMask (((u 0).val : ℝ) - env.get ti a) *
      zeroMask (((u 1).val : ℝ) - env.get xi b) *
      (jetValue ot (u 2).val (env.get t d) * jetValue ox (u 3).val (env.get x e)) : ℝ) : ℂ)
  trans ∑ u, ∑ a, ∑ b, ∑ d, ∑ e, term u a b d e
  · change (∑ u : Coord [f.nt,f.nx,f.dt+1,f.dx+1],
      ∑ a : Coord [], ∑ b : Coord [], ∑ d : Coord [], ∑ e : Coord [], _) = _
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun e _ => ?_
    change env.get c u * ((zeroMask (((u 0).val : ℝ) - env.get ti a) *
      zeroMask (((u 1).val : ℝ) - env.get xi b) *
      ((derivativeAt _ ot _).eval _ * (derivativeAt _ ox _).eval _) : ℝ) : ℂ) = _
    rw [derivativeAt_eval _ _ _ (u 2).val _ rfl, derivativeAt_eval _ _ _ (u 3).val _ rfl]
    rfl
  · have scalar (a : Coord []) : a = o := funext fun z => Fin.elim0 z
    have sumScalar (g : Coord [] → ℂ) : ∑ a, g a = g o := by
      simpa only [scalar] using (show (∑ _ : Coord [], g o) = g o by simp [Coord])
    simp only [sumScalar, term, ht, hx]
    rw [sum_coeffs]
    change (∑ l : Fin f.nt, ∑ m : Fin f.nx, ∑ p : Fin (f.dt+1), ∑ q : Fin (f.dx+1),
      env.get c (coeffCoord l m p q) *
        ((zeroMask ((l.val : ℝ) - i.val) * zeroMask ((m.val : ℝ) - j.val) *
          (jetValue ot p.val (env.get t o) * jetValue ox q.val (env.get x o)) : ℝ) : ℂ)) = _
    have mask {n : ℕ} (a b : Fin n) :
        zeroMask ((a.val : ℝ) - b.val) = if a = b then 1 else 0 := by
      simp only [zeroMask_eq, sub_eq_zero, Nat.cast_inj, Fin.ext_iff]
    simp only [mask, ite_mul, one_mul, zero_mul, apply_ite (fun r : ℝ => (r : ℂ)),
      Complex.ofReal_zero, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The tensor jet reads the same piece as the decoded pressure spline. -/
theorem splineJet_eval (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (k : Fin f.count)
    (t x : ℝ) :
    let c := coefficients f off k w
    let i := radialCell f off w t
    let j := heightCell f off w x
    (splineJet f).eval (.cons (radialKnots f off w) (.cons (heightKnots f off w)
      (.cons c (.cons (fun _ => t) (.cons (fun _ => x) .nil))))) =
      .cons (fun _ => cellValue f c i j t x)
        (.cons (fun _ => cellPartialT f c i j t x)
          (.cons (fun _ => cellPartialX f c i j t x) .nil)) := by
  intro c i j
  let env : Tuple Tensor [Vec (f.nt+1),Vec (f.nx+1),FieldCoeffs f,R0,R0] :=
    .cons (radialKnots f off w) (.cons (heightKnots f off w)
      (.cons c (.cons (fun _ => t) (.cons (fun _ => x) .nil))))
  let ti := (stepIndex f.nt .here (.next (.next (.next .here)))).eval env
  let xi := (stepIndex f.nx (.next (.next .here))
    (.next (.next (.next (.next (.next .here)))))).eval (.cons ti env)
  have ht (o : Coord []) : ti o = (i.val : ℝ) := stepIndex_eval _ _ env o
  have hx (o : Coord []) : xi o = (j.val : ℝ) := stepIndex_eval _ _ (.cons ti env) o
  let eval (ot ox : ℕ) :
      Step [R0,R0,Vec (f.nt+1),Vec (f.nx+1),FieldCoeffs f,R0,R0] C0 :=
    splineJetComponent Slot.here.next.next.next.next Slot.here.next .here
      Slot.here.next.next.next.next.next Slot.here.next.next.next.next.next.next ot ox
  let e : Tuple Tensor [R0,R0,Vec (f.nt+1),Vec (f.nx+1),FieldCoeffs f,R0,R0] :=
    .cons xi (.cons ti env)
  change (Tuple.cons ((eval 0 0).eval e) (.cons ((eval 1 0).eval e)
    (.cons ((eval 0 1).eval e) .nil)) : Tuple Tensor [C0,C0,C0]) = _
  have component (ot ox : ℕ) (o : Coord []) :
      (eval ot ox).eval e o = ∑ p : Fin (f.dt+1), ∑ q : Fin (f.dx+1),
        c (coeffCoord i j p q) * ((jetValue ot p.val t * jetValue ox q.val x : ℝ) : ℂ) :=
    splineJetComponent_eval _ _ _ _ _ e o i j ot ox (ht o) (hx o)
  have v : (eval 0 0).eval e = fun _ => cellValue f c i j t x := by
    funext o
    rw [component]
    simp [cellValue, jetValue, Complex.ofReal_mul, Complex.ofReal_pow]
  have vt : (eval 1 0).eval e = fun _ => cellPartialT f c i j t x := by
    funext o
    rw [component]
    simp [cellPartialT, jetValue, Complex.ofReal_mul, Complex.ofReal_pow]
  have vx : (eval 0 1).eval e = fun _ => cellPartialX f c i j t x := by
    funext o
    rw [component]
    simp [cellPartialX, jetValue, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
  rw [v, vt, vx]

end
end AlpogeBuckmaster.Translation.PressureShape
