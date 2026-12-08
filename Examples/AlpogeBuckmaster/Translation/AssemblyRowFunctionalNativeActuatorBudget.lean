import Certificate.AssemblyRowFunctionalNativeActuatorBudget
import Translation.AssemblyRowFunctionalNativeActuatorProgram
import Translation.RowGram
import Translation.AssemblyRowFunctionalBudgets

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open CellPolynomials TensorMap
open ComplexNode.CoordinateEvaluation (sum_scalar gate_cast)
open private endpoint_eval from Translation.AssemblyRowFunctionalNativeActuatorProgram
open private AlpogeBuckmaster.Translation.PairSurrogate.Native.add from Certificate.PairSurrogateNativeBudget
open private withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
open private gate gate_fin from Auxiliary.AssemblyEliminationChecks
open private marginTable from Translation.AssemblyRowFunctionalBudgets
noncomputable section

private theorem column_at (a : Tensor (CMat (d+1) (d+1))) (c : Fin 3) (r z : Fin (d+1)) :
    ((envelopeColumn d).eval (.cons a .nil)).get .here (coeffCoord 0 c r z) =
      if c = 0 then a (pairCoord r z) else 0 := by
  let gate := fun (i j : Fin (d+1)) => (ComplexNode.CoordinateEvaluation.gate i j : ℂ)
  change (∑ u : Coord [d+1,d+1], (if (c.val : ℤ) - 0 = 0 then 1 else 0 : ℤ) *
    a u * gate r (u 0) * gate z (u 1)) = _
  rw [sumMatrix]
  change (∑ i : Fin (d+1), ∑ j : Fin (d+1), (if (c.val : ℤ) - 0 = 0 then 1 else 0 : ℤ) *
    a (pairCoord i j) * gate r i * gate z j) = _
  simp [gate, gate_cast, mul_ite]

private theorem readMatrixReal (a : Tensor (CMat 1 1)) :
    (∑ u : Coord [1,1], (a u).re) = (a (pairCoord 0 0)).re := by
  rw [sumMatrix]
  simp only [Fin.sum_univ_one]

theorem envelopeCost_at (walls : TensorMap [P] [Vec 4]) (coef : TensorMap [P] [CMat (d+1) (d+1)])
    (w : Tensor P) (valid : IsCellBox (CellLeafQuery.decodeBox walls w)) :
    scalar (envelopeCost walls coef) w =
      (polynomialPairing (CellLeafQuery.decodeBox walls w) (decodeCellPoly d (read coef w)) (decodeCellPoly d (read coef w))).re := by
  let K := CellLeafQuery.decodeBox walls w
  let E := decodeCellPoly d (read coef w)
  unfold scalar read envelopeCost
  simp only [pipeMaps_eval, pairMaps_eval]
  rw [read_eval coef, read_eval walls]
  simp only [endpoints, pairMaps_eval, endpoint_eval]
  let a := ((envelopeColumn d).eval (.cons (read coef w) .nil)).get .here
  let g := (testBlockMatrix 1 d d).eval (.cons a (.cons (fun _ => K.r₁) (.cons (fun _ => K.r₂)
    (.cons (fun _ => K.z₁) (.cons (fun _ => K.z₂) .nil)))))
  change ((tensorMap [a] =>
    letTensor out : R0 := ∑ᵀ over [a[i,j]] => a.re;
    yieldTensors [out] : TensorMap [CMat 1 1] [R0]).eval g).get .here (fun j => j.elim0) =
      (polynomialPairing K E E).re
  have out : g = .cons (g.get .here) .nil := by cases g with | cons b t => cases t; rfl
  rw [out]
  change (∑ u : Coord [1,1], (g.get .here u).re) = _
  rw [readMatrixReal]
  apply congrArg Complex.re
  change (g.get .here (pairCoord 0 0)) = polynomialPairing K E E
  rw [gram_eval_integral a K valid, polynomialPairing_eq K valid]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with p
  congr 1
  have poly : ∀ c : Fin 3, (tablePoly a 0 c).eval K p = if c = 0 then E.eval K p else 0 := by
    intro c
    by_cases hc : c = 0
    · simp only [hc, ite_true, CellPoly.eval, tablePoly, a, column_at]
      rfl
    · simp [CellPoly.eval, tablePoly, a, column_at, hc]
  simp only [poly, Fin.sum_univ_three]
  simp

private theorem eval_sub {V : Kind → Type} (f : ∀ {k}, V k → Scalar k)
    (a b : Expr V .real) : (a-b).eval f = a.eval f - b.eval f := rfl

private theorem sumEntry_eval (a b : ℝ) :
    AlpogeBuckmaster.Translation.PairSurrogate.Native.add.eval
      (.cons (fun _ => a) (.cons (fun _ => b) .nil)) = .cons (fun _ => a+b) .nil := by
  apply congrArg (fun v : Tensor R0 => Tuple.cons v .nil)
  funext o
  simp [Step.eval, withVars, scalarSlot, sumPositions, Expr.eval, lookup, Tuple.get,
    selectTensors]

private theorem total_at (xs : List (TensorMap [P] [R0])) (w : Tensor P) :
    scalar (PairSurrogate.Native.total xs) w = (xs.map fun x => scalar x w).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    change scalar ((a.pairMaps (PairSurrogate.Native.total xs)).pipeMaps
      AlpogeBuckmaster.Translation.PairSurrogate.Native.add) w = _
    unfold scalar read
    rw [pipeMaps_eval,pairMaps_eval,scalar_eval a,scalar_eval (PairSurrogate.Native.total xs)]
    rw [show (Tuple.cons (F := Tensor) (a := R0) (fun _ => scalar a w) .nil).append
      (.cons (a := R0) (fun _ => scalar (PairSurrogate.Native.total xs) w) .nil) =
      .cons (a := R0) (fun _ => scalar a w) (.cons (a := R0) (fun _ => scalar (PairSurrogate.Native.total xs) w) .nil) from rfl,
      sumEntry_eval]
    rfl

theorem budget_of_projection (cap : TensorMap [P] [R0]) (moments : List (TensorMap [P] [R0]))
    (regions : List (Region P Tests)) (w : (certificate regions).witness)
    (pass : actuatorBudgetCheck cap moments ∈ regions) :
    (moments.map fun a => scalar a w.val).sum ≤ scalar cap w.val := by
  apply sub_nonneg.mp
  refine (nonnegative_iff_positive_slack _).2 fun ε hε => ?_
  have h := project regions w _ pass 0 0 0 0 ε hε
  unfold actuatorBudgetCheck Region.Mem at h
  simp only [pipeMaps_eval,pairMaps_eval] at h
  rw [show (base P).eval (.cons w.val (inputs 0 0 0 0 ε)) = .cons w.val .nil from rfl,
    scalar_eval cap, scalar_eval (PairSurrogate.Native.total moments),
    show (slack P).eval (.cons w.val (inputs 0 0 0 0 ε)) = .cons (fun _ => ε) .nil from rfl] at h
  have pos := h.1 (fun j => j.elim0)
  simp only [withVars, scalarSlot, Step.eval, Expr.eval, eval_sub,
    selectTensors, sumPositions, lookup, Tuple.get, Tuple.append] at pos
  simpa [Coord,total_at] using pos

theorem weakMargins_of_nonneg {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, 0 ≤ f i) :
    WeakMargins f := by
  intro args hp
  cases args with
  | cons ε tail =>
    cases tail
    let o : Coord [] := fun j => j.elim0
    have eq : ε = fun _ => ε o := by
      funext c
      exact congrArg ε (funext fun j => j.elim0)
    rw [eq] at hp ⊢
    unfold Region.Mem at hp ⊢
    refine ⟨fun u => ?_, trivial⟩
    change 0 < ∑ j : Coord [Fintype.card I], ∑ _ : Coord [],
      (marginTable f j + ε o) * gate (u 0).val (j 0).val
    simp only [sum_scalar, sumVector]
    let i : Fin (Fintype.card I) := u 0
    change 0 < ∑ j : Fin (Fintype.card I),
      (f ((Fintype.equivFin I).symm j) + ε o) * gate i.val j.val
    have pick (j : Fin (Fintype.card I)) : gate i.val j.val = if i = j then 1 else 0 :=
      gate_fin i j
    simp only [pick, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact add_pos_of_nonneg_of_pos (h ((Fintype.equivFin I).symm i)) (hp.1 o)

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
